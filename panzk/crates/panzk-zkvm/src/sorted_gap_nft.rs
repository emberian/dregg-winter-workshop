//! Run-grouped multi-insert Sorted-Gap Nullifier Tree (`SortedGapTree`) backed by `dsig-slab`
//! (`WordAndCo` + `SimdWordAndCo` + `KeccakSponge1BlockCo` (`TurboShake12`) + `OnePad_ν` `ChannelCo`).
//!
//! # Architecture
//!
//! The global Sorted-Gap Nullifier Tree maintains a binary `TurboShake12` Merkle tree of depth `D`
//! over 400-bit (`Digest50` = `[u8; 50]`) gap leaves `(lo, hi)` partitioning `(0, 2^400 - 1)`:
//!
//! * **Genesis:** slot `0` holds `(KEY_MIN, KEY_MAX) = (0, 2^400 - 1)`, `next_free_idx = 1`, and
//!   all unused tail slots `idx >= next_free_idx` hold `GapLeaf::EMPTY = (0, 0)` (hash
//!   `TurboSHAKE256(0^100, DOMAIN_LEAF, 50)`). Since every live leaf satisfies `lo < hi`, live
//!   leaves and empty slots are strictly disjoint.
//! * **Run-grouped batch insertion:** when a block inserts `B >= 1` sorted nullifiers
//!   `nf_0 < nf_1 < ... < nf_{B-1}`, `m >= 2` nullifiers can land inside the **same** pre-state
//!   gap `(lo, hi)`. Grouping sorted nullifiers into contiguous runs
//!   `lo_r < nf_{r,0} < nf_{r,1} < ... < nf_{r,m_r - 1} < hi_r` with `hi_r <= lo_{r+1}`:
//!   1. Authenticates ONE pre-state Merkle path for `(lo_r, hi_r)` at `slot_r < pre_next_free_idx`,
//!      updating `slot_r` in-place to `(lo_r, nf_{r,0})`.
//!   2. Appends `(nf_{r,0}, nf_{r,1}), ..., (nf_{r,m_r - 1}, hi_r)` at monotonic tail slots
//!      `cur_next .. cur_next + m_r - 1` (each proving `GapLeaf::EMPTY` before overwriting).
//! * **`dsig-slab` proof (`prove_batch_nullifier_insert` / `verify_batch_nullifier_insert`):**
//!   - `batch_logic` (`WordAndCo`): 400-bit ripple-borrow strict `<` / `<=` ordering checks,
//!     canonical 400-bit checks, bounds `slot_r < pre_next_free_idx` and `post_next_free_idx <= 2^D`,
//!     and sequential root chaining from `pre_root` to `post_root`.
//!   - `merkle_step` (`SimdWordAndCo`): one lane per slot update (`U = R + B`), verifying
//!     path-bit extraction, branchless sibling muxes, 100-byte packing, and root matching.
//!   - `leaf_keccak` & `node_keccak` (`KeccakSponge1BlockCo(TurboShake12)`, 100-byte message,
//!     `DOMAIN_LEAF = 0x1A` and `DOMAIN_NODE = 0x1B`): proves every leaf and internal node hash.
//!   - `update_chan` & `hash_chan` (`ChannelCo` with `OnePad_ν` ragged GKR): balances all update
//!     and hash tuples across unequal-depth ports in one shared GKR walk per channel.

use core::cmp::Ordering;
use std::collections::HashMap;

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::keccak::{
    DIGEST_BYTES, DOMAIN_LEAF, DOMAIN_NFT_STATE, DOMAIN_NODE, hash_leaf, hash_node, turboshake256,
};
use dsig_field::rng::XofRng;
use dsig_slab::channel::{ChannelCo, ChannelPort, ChannelProof};
use dsig_slab::keccak::{KeccakCo, KeccakSponge1BlockCo, SpongeProof, Variant as KeccakVariant};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{
    BitAndEntry, ShiftOp, SimdWordAndCo, SimdWordAndProof, WordAndCo, WordAndProof, WordLin,
    WordSystem,
};
use dsig_slab::{Layout, SegId, SlabOpening, SlabProver, SlabVerifier};

/// 400-bit (`50`-byte) `TurboShake12` digest and nullifier key domain.
pub type Digest50 = dsig_field::keccak::Digest;

/// 400-bit (`50`-byte) state commitment cryptographically binding BOTH `merkle_root` and
/// `next_free_idx`:
/// `TurboShake12("NFT_STATE_V1" || merkle_root_50 || next_free_idx_le8, DOMAIN_NFT_STATE, 50)`.
pub type NftStateDigest = Digest50;

/// Domain prefix inside the 70-byte [`NftStateDigest`] preimage.
pub const NFT_STATE_TAG: [u8; 12] = *b"NFT_STATE_V1";
/// Byte length of the [`NftStateDigest`] single-block TurboSHAKE256 preimage (`12 + 50 + 8 = 70`).
pub const NFT_STATE_MSG_BYTES: usize = NFT_STATE_TAG.len() + DIGEST_BYTES + 8;

const NFT_STATE_TAG_W0: u64 = u64::from_le_bytes(*b"NFT_STAT");
const NFT_STATE_TAG_W1_LO: u64 = u32::from_le_bytes(*b"E_V1") as u64;

/// Minimum sentinel key `0`.
pub const KEY_MIN: Digest50 = [0x00; DIGEST_BYTES];
/// Maximum sentinel key `2^400 - 1`.
pub const KEY_MAX: Digest50 = [0xFF; DIGEST_BYTES];
/// Maximum supported Merkle tree depth (`2^40` leaves).
pub const MAX_TREE_DEPTH: usize = 40;

const PROTOCOL_GAP_NFT: &[u8] = b"panzk-zkvm/sorted-gap-nft/v2";

/// Encode the canonical 70-byte preimage `"NFT_STATE_V1" || merkle_root_50 || next_free_idx_le8`.
#[inline]
pub fn encode_nft_state_msg(merkle_root: &Digest50, next_free_idx: u64) -> [u8; NFT_STATE_MSG_BYTES] {
    let mut msg = [0u8; NFT_STATE_MSG_BYTES];
    msg[..12].copy_from_slice(&NFT_STATE_TAG);
    msg[12..62].copy_from_slice(merkle_root);
    msg[62..70].copy_from_slice(&next_free_idx.to_le_bytes());
    msg
}

/// Compute the canonical 50-byte [`NftStateDigest`] committing both `merkle_root` and
/// `next_free_idx` via one-block `TurboShake12` (`DOMAIN_NFT_STATE`).
#[inline]
pub fn nft_state_digest(merkle_root: &Digest50, next_free_idx: u64) -> NftStateDigest {
    let msg = encode_nft_state_msg(merkle_root, next_free_idx);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
    out
}

/// Pack [`encode_nft_state_msg`] (70 bytes) into 9 little-endian `u64` words (upper 16 bits of
/// word 8 are zero), matching the in-circuit `state_keccak` input layout.
#[inline]
pub fn pack_nft_state_msg_words(merkle_root: &Digest50, next_free_idx: u64) -> [u64; 9] {
    let mut buf = [0u8; 72];
    buf[..NFT_STATE_MSG_BYTES].copy_from_slice(&encode_nft_state_msg(merkle_root, next_free_idx));
    core::array::from_fn(|k| u64::from_le_bytes(buf[8 * k..8 * k + 8].try_into().unwrap()))
}

/// Unsigned 400-bit little-endian integer comparison on [`Digest50`].
#[inline]
pub fn cmp_digest50(a: &Digest50, b: &Digest50) -> Ordering {
    for i in (0..DIGEST_BYTES).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            ord => return ord,
        }
    }
    Ordering::Equal
}

/// Construct a [`Digest50`] from a `u64` placed in the low 8 little-endian bytes.
#[inline]
pub fn digest50_from_u64(v: u64) -> Digest50 {
    let mut out = [0u8; DIGEST_BYTES];
    out[..8].copy_from_slice(&v.to_le_bytes());
    out
}

/// Unpack a 400-bit [`Digest50`] into 7 little-endian `u64` words (upper 48 bits of word 6 are 0).
#[inline]
pub fn digest50_to_words(d: &Digest50) -> [u64; 7] {
    let mut w = [0u64; 7];
    for (k, slot) in w.iter_mut().take(6).enumerate() {
        *slot = u64::from_le_bytes(d[8 * k..8 * k + 8].try_into().unwrap());
    }
    w[6] = u16::from_le_bytes([d[48], d[49]]) as u64;
    w
}

/// Pack two 50-byte digests `a || b` (100 bytes) into 13 little-endian `u64` words (upper 32 bits
/// of word 12 are 0), matching the `KeccakSponge1BlockCo` 100-byte input state layout.
#[inline]
pub fn pack_two_digests_words(a: &Digest50, b: &Digest50) -> [u64; 13] {
    let mut buf = [0u8; 104];
    buf[..50].copy_from_slice(a);
    buf[50..100].copy_from_slice(b);
    core::array::from_fn(|k| u64::from_le_bytes(buf[8 * k..8 * k + 8].try_into().unwrap()))
}

/// One leaf `(lo, hi)` of the Sorted-Gap Nullifier Tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GapLeaf {
    pub lo: Digest50,
    pub hi: Digest50,
}

impl GapLeaf {
    /// Distinguished empty tail slot `(0, 0)` (not live since `!(lo < hi)`).
    pub const EMPTY: Self = Self { lo: KEY_MIN, hi: KEY_MIN };

    #[inline]
    pub fn is_live(&self) -> bool {
        cmp_digest50(&self.lo, &self.hi) == Ordering::Less
    }

    #[inline]
    pub fn to_bytes(&self) -> [u8; 2 * DIGEST_BYTES] {
        let mut out = [0u8; 2 * DIGEST_BYTES];
        out[..DIGEST_BYTES].copy_from_slice(&self.lo);
        out[DIGEST_BYTES..].copy_from_slice(&self.hi);
        out
    }

    /// 1-block `TurboShake12` leaf hash (`DOMAIN_LEAF = 0x1A`, 100 bytes -> 50 bytes).
    #[inline]
    pub fn hash(&self) -> Digest50 {
        hash_leaf(&self.to_bytes())
    }
}

/// 1-block `TurboShake12` internal Merkle node hash (`DOMAIN_NODE = 0x1B`, 100 bytes -> 50 bytes).
#[inline]
pub fn hash_merkle_node(left: &Digest50, right: &Digest50) -> Digest50 {
    hash_node(left, right)
}

/// Recompute the Merkle root from `(leaf_hash, idx, siblings)`.
pub fn merkle_root_from_path(leaf_hash: Digest50, idx: u64, siblings: &[Digest50]) -> Digest50 {
    let mut cur = leaf_hash;
    for (level, sib) in siblings.iter().enumerate() {
        cur = if ((idx >> level) & 1) == 1 {
            hash_merkle_node(sib, &cur)
        } else {
            hash_merkle_node(&cur, sib)
        };
    }
    cur
}

/// Errors returned by [`SortedGapTree`] and batch nullifier proving/verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GapNftError {
    InvalidDepth,
    EmptyBatch,
    OutOfRange,
    UnsortedNullifiers,
    DuplicateNullifier,
    AlreadySpent,
    TreeFull,
    InvalidWitness(String),
    Layout(String),
    Prove(String),
    Verify(String),
}

/// One contiguous run of sorted nullifiers landing inside the same pre-state gap leaf `(lo, hi)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GapRun {
    pub slot: u64,
    pub pre_leaf: GapLeaf,
    pub nullifiers: Vec<Digest50>,
}

/// One sequential Merkle slot update (either in-place gap split or monotonic tail append).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotUpdateWitness {
    pub idx: u64,
    pub old_leaf: GapLeaf,
    pub new_leaf: GapLeaf,
    pub siblings: Vec<Digest50>,
    pub old_root: Digest50,
    pub new_root: Digest50,
}

/// Public statement for a run-grouped sorted-gap nullifier batch insertion.
///
/// Validators retain a SINGLE `50 B` [`NftStateDigest`] commitment (`pre_state_digest ->
/// post_state_digest`) that cryptographically binds BOTH the Merkle root and `next_free_idx` via
/// `TurboShake12("NFT_STATE_V1" || merkle_root_50 || next_free_idx_le8, DOMAIN_NFT_STATE, 50)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchInsertStatement {
    pub depth: usize,
    pub pre_state_digest: NftStateDigest,
    pub post_state_digest: NftStateDigest,
    /// Strictly ascending block nullifiers `nf_0 < nf_1 < ... < nf_{B-1}`.
    pub nullifiers: Vec<Digest50>,
}

impl BatchInsertStatement {
    pub fn to_bytes(&self, run_lengths: &[usize]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.depth as u64).to_le_bytes());
        out.extend_from_slice(&self.pre_state_digest);
        out.extend_from_slice(&self.post_state_digest);
        out.extend_from_slice(&(self.nullifiers.len() as u64).to_le_bytes());
        for nf in &self.nullifiers {
            out.extend_from_slice(nf);
        }
        out.extend_from_slice(&(run_lengths.len() as u64).to_le_bytes());
        for &m in run_lengths {
            out.extend_from_slice(&(m as u64).to_le_bytes());
        }
        out
    }
}

/// Complete prover witness for a run-grouped batch insertion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchInsertWitness {
    pub statement: BatchInsertStatement,
    pub pre_root: Digest50,
    pub post_root: Digest50,
    pub pre_next_free_idx: u64,
    pub post_next_free_idx: u64,
    pub runs: Vec<GapRun>,
    pub updates: Vec<SlotUpdateWitness>,
}

/// Sparse `Digest50` `TurboShake12` Sorted-Gap Nullifier Tree of configurable depth `D`.
#[derive(Clone, Debug)]
pub struct SortedGapTree {
    depth: usize,
    leaves: Vec<GapLeaf>,
    zero_hashes: Vec<Digest50>,
    nodes: HashMap<(usize, u64), Digest50>,
}

impl SortedGapTree {
    /// Create a genesis Sorted-Gap Nullifier Tree of depth `depth` (`1..=MAX_TREE_DEPTH`)
    /// containing the single sentinel gap `(KEY_MIN, KEY_MAX)` at slot `0`.
    pub fn new(depth: usize) -> Result<Self, GapNftError> {
        if depth == 0 || depth > MAX_TREE_DEPTH {
            return Err(GapNftError::InvalidDepth);
        }
        let mut zero_hashes = Vec::with_capacity(depth + 1);
        zero_hashes.push(GapLeaf::EMPTY.hash());
        for _ in 0..depth {
            let prev = *zero_hashes.last().unwrap();
            zero_hashes.push(hash_merkle_node(&prev, &prev));
        }
        let mut tree = Self {
            depth,
            leaves: vec![GapLeaf { lo: KEY_MIN, hi: KEY_MAX }],
            zero_hashes,
            nodes: HashMap::new(),
        };
        tree.write_node_path(0, tree.leaves[0].hash());
        Ok(tree)
    }

    #[inline]
    pub fn depth(&self) -> usize {
        self.depth
    }

    #[inline]
    pub fn capacity(&self) -> u64 {
        1u64 << self.depth
    }

    #[inline]
    pub fn next_free_idx(&self) -> u64 {
        self.leaves.len() as u64
    }

    #[inline]
    pub fn root(&self) -> Digest50 {
        self.node_hash(self.depth, 0)
    }

    /// Single `50 B` state commitment binding BOTH [`Self::root`] and [`Self::next_free_idx`].
    #[inline]
    pub fn state_digest(&self) -> NftStateDigest {
        nft_state_digest(&self.root(), self.next_free_idx())
    }

    #[inline]
    pub fn leaf(&self, idx: u64) -> GapLeaf {
        self.leaves.get(idx as usize).copied().unwrap_or(GapLeaf::EMPTY)
    }

    #[inline]
    pub fn live_leaves(&self) -> &[GapLeaf] {
        &self.leaves
    }

    fn node_hash(&self, level: usize, idx: u64) -> Digest50 {
        self.nodes.get(&(level, idx)).copied().unwrap_or(self.zero_hashes[level])
    }

    fn write_node_path(&mut self, leaf_idx: u64, leaf_hash: Digest50) {
        let mut idx = leaf_idx;
        let mut cur = leaf_hash;
        self.nodes.insert((0, idx), cur);
        for level in 0..self.depth {
            let sib = self.node_hash(level, idx ^ 1);
            cur = if (idx & 1) == 1 {
                hash_merkle_node(&sib, &cur)
            } else {
                hash_merkle_node(&cur, &sib)
            };
            idx >>= 1;
            self.nodes.insert((level + 1, idx), cur);
        }
    }

    /// Return the `depth` sibling hashes authenticating slot `idx` against [`Self::root`].
    pub fn merkle_path(&self, idx: u64) -> Vec<Digest50> {
        let mut out = Vec::with_capacity(self.depth);
        let mut cur_idx = idx;
        for level in 0..self.depth {
            out.push(self.node_hash(level, cur_idx ^ 1));
            cur_idx >>= 1;
        }
        out
    }

    /// Check whether `nf` is already spent (appears as an internal `lo` boundary in `(KEY_MIN, KEY_MAX)`).
    pub fn contains_nullifier(&self, nf: &Digest50) -> bool {
        if cmp_digest50(nf, &KEY_MIN) != Ordering::Greater || cmp_digest50(nf, &KEY_MAX) != Ordering::Less {
            return false;
        }
        self.leaves.iter().any(|g| g.lo == *nf)
    }

    /// Locate the unique pre-state live gap leaf `(lo, hi)` strictly containing `nf` (`lo < nf < hi`).
    pub fn find_containing_gap(&self, nf: &Digest50) -> Option<(u64, GapLeaf)> {
        if cmp_digest50(nf, &KEY_MIN) != Ordering::Greater || cmp_digest50(nf, &KEY_MAX) != Ordering::Less {
            return None;
        }
        for (slot, &g) in self.leaves.iter().enumerate() {
            if cmp_digest50(&g.lo, nf) == Ordering::Less && cmp_digest50(nf, &g.hi) == Ordering::Less {
                return Some((slot as u64, g));
            }
        }
        None
    }

    /// Group a strictly sorted slice of fresh nullifiers into contiguous target-gap runs.
    pub fn group_runs(&self, sorted_nfs: &[Digest50]) -> Result<Vec<GapRun>, GapNftError> {
        if sorted_nfs.is_empty() {
            return Err(GapNftError::EmptyBatch);
        }
        for (i, nf) in sorted_nfs.iter().enumerate() {
            if cmp_digest50(nf, &KEY_MIN) != Ordering::Greater || cmp_digest50(nf, &KEY_MAX) != Ordering::Less {
                return Err(GapNftError::OutOfRange);
            }
            if i > 0 {
                match cmp_digest50(&sorted_nfs[i - 1], nf) {
                    Ordering::Less => {}
                    Ordering::Equal => return Err(GapNftError::DuplicateNullifier),
                    Ordering::Greater => return Err(GapNftError::UnsortedNullifiers),
                }
            }
        }
        let mut runs: Vec<GapRun> = Vec::new();
        for &nf in sorted_nfs {
            let (slot, pre_leaf) = self.find_containing_gap(&nf).ok_or(GapNftError::AlreadySpent)?;
            if let Some(last) = runs.last_mut() {
                if last.slot == slot {
                    last.nullifiers.push(nf);
                    continue;
                }
            }
            runs.push(GapRun { slot, pre_leaf, nullifiers: vec![nf] });
        }
        Ok(runs)
    }

    /// Apply a strictly sorted batch of nullifiers via run-grouped multi-insert, advancing the
    /// tree in-place and returning the complete [`BatchInsertWitness`] for proof generation.
    pub fn apply_batch(&mut self, sorted_nfs: &[Digest50]) -> Result<BatchInsertWitness, GapNftError> {
        let runs = self.group_runs(sorted_nfs)?;
        let pre_root = self.root();
        let pre_next_free_idx = self.next_free_idx();
        let batch_len = sorted_nfs.len() as u64;
        let post_next_free_idx = pre_next_free_idx
            .checked_add(batch_len)
            .ok_or(GapNftError::TreeFull)?;
        if post_next_free_idx > self.capacity() {
            return Err(GapNftError::TreeFull);
        }

        let mut updates = Vec::with_capacity(runs.len() + sorted_nfs.len());
        for run in &runs {
            // 1. In-place update of existing gap slot `(lo, hi) -> (lo, nf_0)`.
            let old_root = self.root();
            let siblings = self.merkle_path(run.slot);
            let new_head = GapLeaf { lo: run.pre_leaf.lo, hi: run.nullifiers[0] };
            self.leaves[run.slot as usize] = new_head;
            self.write_node_path(run.slot, new_head.hash());
            let new_root = self.root();
            updates.push(SlotUpdateWitness {
                idx: run.slot,
                old_leaf: run.pre_leaf,
                new_leaf: new_head,
                siblings,
                old_root,
                new_root,
            });

            // 2. Monotonic tail appends `(nf_0, nf_1), ..., (nf_{m-1}, hi)`.
            let m = run.nullifiers.len();
            for k in 0..m {
                let tail_idx = self.next_free_idx();
                let old_root = self.root();
                let siblings = self.merkle_path(tail_idx);
                let next_hi = if k + 1 < m { run.nullifiers[k + 1] } else { run.pre_leaf.hi };
                let new_leaf = GapLeaf { lo: run.nullifiers[k], hi: next_hi };
                self.leaves.push(new_leaf);
                self.write_node_path(tail_idx, new_leaf.hash());
                let new_root = self.root();
                updates.push(SlotUpdateWitness {
                    idx: tail_idx,
                    old_leaf: GapLeaf::EMPTY,
                    new_leaf,
                    siblings,
                    old_root,
                    new_root,
                });
            }
        }

        let post_root = self.root();
        let pre_state_digest = nft_state_digest(&pre_root, pre_next_free_idx);
        let post_state_digest = nft_state_digest(&post_root, post_next_free_idx);
        let statement = BatchInsertStatement {
            depth: self.depth,
            pre_state_digest,
            post_state_digest,
            nullifiers: sorted_nfs.to_vec(),
        };
        Ok(BatchInsertWitness {
            statement,
            pre_root,
            post_root,
            pre_next_free_idx,
            post_next_free_idx,
            runs,
            updates,
        })
    }
}

// ------------------------------------------------------------------------------------------------
// `WordSystem` constraint builders for 400-bit ordering, packing, and Merkle transition steps
// ------------------------------------------------------------------------------------------------

fn shift_lin_id(lin: &WordLin, shift: ShiftOp) -> WordLin {
    let mut terms = Vec::with_capacity(lin.terms.len());
    for &(w, op) in &lin.terms {
        debug_assert_eq!(op, ShiftOp::Id);
        terms.push((w, shift));
    }
    WordLin { terms, constant: shift.apply(lin.constant) }
}

fn add64_entry(x: &WordLin, y: &WordLin, sum_word: usize, carry_in: bool) -> BitAndEntry {
    let s = WordLin::word(sum_word);
    let xys = x.xor_with(y).xor_with(&s);
    let cin = WordLin::from_const(u64::from(carry_in));
    BitAndEntry {
        a: shift_lin_id(&y.xor_with(&s), ShiftOp::Sll(1)),
        b: shift_lin_id(&x.xor_with(&s), ShiftOp::Sll(1)),
        c: xys.xor_with(&cin).xor_with(&shift_lin_id(&xys, ShiftOp::Sll(1))),
    }
}

fn sub64_borrow_bit_entry(x: &WordLin, y: &WordLin, diff_word: usize, borrow_word: usize) -> BitAndEntry {
    let ny = y.xor_with(&WordLin::from_const(!0u64));
    let d = WordLin::word(diff_word);
    let sh = ShiftOp::Srl(63);
    BitAndEntry {
        a: shift_lin_id(&ny.xor_with(&d), sh),
        b: shift_lin_id(&x.xor_with(&d), sh),
        c: WordLin::word(borrow_word)
            .xor_with(&shift_lin_id(&x.xor_with(&ny).xor_with(&d), sh))
            .xor_with(&WordLin::from_const(1)),
    }
}

/// Evaluable 64-bit word circuit builder generating both a `WordSystem` and deterministic witness
/// derivation ops for internal computed words.
#[derive(Clone, Debug)]
enum DeriveOp {
    Const { dst: usize, val: u64 },
    Xor { dst: usize, a: usize, b: usize },
    Add64Const { dst: usize, a: usize, k: u64 },
    Sub64Borrow { diff: usize, borrow: usize, a: usize, b: usize },
    Bit0ToMask { dst: usize, bit: usize },
    Mux { dst: usize, mask: usize, if_one: usize, if_zero: usize },
    ShiftBit0 { dst: usize, src: usize, shift: u8 },
    PackJoin { dst: usize, lo_src: usize, hi_src: usize, lo_is_full_word: bool },
    PackTagRoot0 { dst: usize, root0: usize },
    PackShift32 { dst: usize, lo_src: usize, hi_src: usize },
    PackRootTailIdx { dst: usize, r5: usize, r6: usize, idx: usize },
    ShiftRight16 { dst: usize, src: usize },
}

fn eval_derive_ops(ops: &[DeriveOp], words: &mut [u64]) {
    for op in ops {
        match *op {
            DeriveOp::Const { dst, val } => words[dst] = val,
            DeriveOp::Xor { dst, a, b } => words[dst] = words[a] ^ words[b],
            DeriveOp::Add64Const { dst, a, k } => words[dst] = words[a].wrapping_add(k),
            DeriveOp::Sub64Borrow { diff, borrow, a, b } => {
                let (d, ov) = words[a].overflowing_sub(words[b]);
                words[diff] = d;
                words[borrow] = u64::from(ov);
            }
            DeriveOp::Bit0ToMask { dst, bit } => words[dst] = 0u64.wrapping_sub(words[bit] & 1),
            DeriveOp::Mux { dst, mask, if_one, if_zero } => {
                words[dst] = words[if_zero] ^ (words[mask] & (words[if_one] ^ words[if_zero]));
            }
            DeriveOp::ShiftBit0 { dst, src, shift } => words[dst] = (words[src] >> shift) & 1,
            DeriveOp::PackJoin { dst, lo_src, hi_src, lo_is_full_word } => {
                let lo = if lo_is_full_word { words[lo_src] >> 48 } else { words[lo_src] };
                words[dst] = lo ^ (words[hi_src] << 16);
            }
            DeriveOp::PackTagRoot0 { dst, root0 } => {
                words[dst] = NFT_STATE_TAG_W1_LO ^ (words[root0] << 32);
            }
            DeriveOp::PackShift32 { dst, lo_src, hi_src } => {
                words[dst] = (words[lo_src] >> 32) ^ (words[hi_src] << 32);
            }
            DeriveOp::PackRootTailIdx { dst, r5, r6, idx } => {
                words[dst] = (words[r5] >> 32) ^ (words[r6] << 32) ^ (words[idx] << 48);
            }
            DeriveOp::ShiftRight16 { dst, src } => {
                words[dst] = words[src] >> 16;
            }
        }
    }
}

struct CircuitBuilder {
    next_word: usize,
    entries: Vec<BitAndEntry>,
    ops: Vec<DeriveOp>,
}

impl CircuitBuilder {
    fn new() -> Self {
        Self { next_word: 0, entries: Vec::new(), ops: Vec::new() }
    }

    fn alloc(&mut self) -> usize {
        let id = self.next_word;
        self.next_word += 1;
        id
    }

    fn alloc_const(&mut self, val: u64) -> usize {
        let w = self.alloc();
        self.assert_const(w, val);
        self.ops.push(DeriveOp::Const { dst: w, val });
        w
    }

    fn alloc_digest50(&mut self) -> [usize; 7] {
        let w: [usize; 7] = core::array::from_fn(|_| self.alloc());
        // Enforce canonical 400-bit encoding: upper 48 bits of word 6 MUST be zero!
        self.entries.push(BitAndEntry {
            a: WordLin::word(w[6]),
            b: WordLin::from_const(!0xFFFFu64),
            c: WordLin::zero(),
        });
        w
    }

    fn assert_bool(&mut self, w: usize) {
        self.entries.push(BitAndEntry {
            a: WordLin::word(w),
            b: WordLin::from_const(!1u64),
            c: WordLin::zero(),
        });
    }

    fn assert_low_bits(&mut self, w: usize, bits: usize) {
        if bits < 64 {
            let mask = !((1u64 << bits) - 1);
            self.entries.push(BitAndEntry {
                a: WordLin::word(w),
                b: WordLin::from_const(mask),
                c: WordLin::zero(),
            });
        }
    }

    fn assert_const(&mut self, w: usize, val: u64) {
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(w).xor_with(&WordLin::from_const(val)),
        });
    }

    fn assert_eq(&mut self, a: usize, b: usize) {
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(a).xor_with(&WordLin::word(b)),
        });
    }

    fn assert_eq_digest50(&mut self, a: [usize; 7], b: [usize; 7]) {
        for k in 0..7 {
            self.assert_eq(a[k], b[k]);
        }
    }

    fn xor(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(dst).xor_with(&WordLin::word(a)).xor_with(&WordLin::word(b)),
        });
        self.ops.push(DeriveOp::Xor { dst, a, b });
        dst
    }

    fn add64_const(&mut self, a: usize, k: u64) -> usize {
        let dst = self.alloc();
        self.entries.push(add64_entry(&WordLin::word(a), &WordLin::from_const(k), dst, false));
        self.ops.push(DeriveOp::Add64Const { dst, a, k });
        dst
    }

    fn sub64_with_borrow(&mut self, a: usize, b: usize) -> (usize, usize) {
        let diff = self.alloc();
        let borrow = self.alloc();
        self.entries.push(add64_entry(
            &WordLin::word(a),
            &WordLin::word(b).xor_with(&WordLin::from_const(!0u64)),
            diff,
            true,
        ));
        self.entries.push(sub64_borrow_bit_entry(&WordLin::word(a), &WordLin::word(b), diff, borrow));
        self.ops.push(DeriveOp::Sub64Borrow { diff, borrow, a, b });
        (diff, borrow)
    }

    fn sub64_borrow_in(&mut self, a: usize, b: usize, borrow_in: usize) -> (usize, usize) {
        let (t, b1) = self.sub64_with_borrow(a, b);
        let (diff, b2) = self.sub64_with_borrow(t, borrow_in);
        let borrow_out = self.xor(b1, b2);
        (diff, borrow_out)
    }

    fn assert_lt_u64(&mut self, a: usize, b: usize) {
        let (_, borrow) = self.sub64_with_borrow(a, b);
        self.assert_const(borrow, 1);
    }

    fn assert_le_u64_const(&mut self, a: usize, bound: u64) {
        let b = self.alloc_const(bound);
        let (_, borrow) = self.sub64_with_borrow(b, a);
        self.assert_const(borrow, 0);
    }

    fn lt_digest50_bit(&mut self, a: [usize; 7], b: [usize; 7]) -> usize {
        let (_, mut borrow) = self.sub64_with_borrow(a[0], b[0]);
        for k in 1..7 {
            (_, borrow) = self.sub64_borrow_in(a[k], b[k], borrow);
        }
        borrow
    }

    fn assert_lt_digest50(&mut self, a: [usize; 7], b: [usize; 7]) {
        let borrow = self.lt_digest50_bit(a, b);
        self.assert_const(borrow, 1);
    }

    fn assert_le_digest50(&mut self, a: [usize; 7], b: [usize; 7]) {
        let borrow = self.lt_digest50_bit(b, a);
        self.assert_const(borrow, 0);
    }

    fn bit0_to_mask(&mut self, bit: usize) -> usize {
        let dst = self.alloc();
        self.entries.push(add64_entry(
            &WordLin::zero(),
            &WordLin::word(bit).xor_with(&WordLin::from_const(!0u64)),
            dst,
            true,
        ));
        self.ops.push(DeriveOp::Bit0ToMask { dst, bit });
        dst
    }

    fn mux(&mut self, mask: usize, if_one: usize, if_zero: usize) -> usize {
        let dst = self.alloc();
        self.entries.push(BitAndEntry {
            a: WordLin::word(mask),
            b: WordLin::word(if_one).xor_with(&WordLin::word(if_zero)),
            c: WordLin::word(dst).xor_with(&WordLin::word(if_zero)),
        });
        self.ops.push(DeriveOp::Mux { dst, mask, if_one, if_zero });
        dst
    }

    fn extract_bit(&mut self, src: usize, shift: u8) -> usize {
        let dst = self.alloc();
        let shifted = if shift == 0 {
            WordLin::word(src)
        } else {
            WordLin::shifted(src, ShiftOp::Srl(shift))
        };
        self.entries.push(BitAndEntry {
            a: shifted,
            b: WordLin::from_const(1),
            c: WordLin::word(dst),
        });
        self.ops.push(DeriveOp::ShiftBit0 { dst, src, shift });
        dst
    }

    /// Pack two canonical 400-bit digests `a || b` into 13 64-bit LE words (100 bytes).
    fn pack_two_digests(&mut self, a: [usize; 7], b: [usize; 7]) -> [usize; 13] {
        let mut out = [0usize; 13];
        out[..6].copy_from_slice(&a[..6]);
        // `out[6] = a[6] ^ (b[0] << 16)`
        let w6 = self.alloc();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(w6)
                .xor_with(&WordLin::word(a[6]))
                .xor_with(&WordLin::shifted(b[0], ShiftOp::Sll(16))),
        });
        self.ops.push(DeriveOp::PackJoin { dst: w6, lo_src: a[6], hi_src: b[0], lo_is_full_word: false });
        out[6] = w6;
        // `out[7 + k] = (b[k] >> 48) ^ (b[k + 1] << 16)` for `k = 0..6`.
        for k in 0..6 {
            let wk = self.alloc();
            self.entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(wk)
                    .xor_with(&WordLin::shifted(b[k], ShiftOp::Srl(48)))
                    .xor_with(&WordLin::shifted(b[k + 1], ShiftOp::Sll(16))),
            });
            self.ops.push(DeriveOp::PackJoin {
                dst: wk,
                lo_src: b[k],
                hi_src: b[k + 1],
                lo_is_full_word: true,
            });
            out[7 + k] = wk;
        }
        out
    }

    /// Pack `"NFT_STATE_V1" || root_50 || next_free_idx_le8` (70 bytes) into 9 little-endian `u64`
    /// words (high 16 bits of word 8 are zero) for `KeccakSponge1BlockCo(TurboShake12)`.
    fn pack_nft_state_msg(&mut self, root: [usize; 7], next_free_idx: usize) -> [usize; 9] {
        let mut out = [0usize; 9];
        // Word 0: bytes 0..8 = "NFT_STAT"
        out[0] = self.alloc_const(NFT_STATE_TAG_W0);
        // Word 1: bytes 8..12 = "E_V1", bytes 12..16 = root[0][0..4]
        let w1 = self.alloc();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(w1)
                .xor_with(&WordLin::from_const(NFT_STATE_TAG_W1_LO))
                .xor_with(&WordLin::shifted(root[0], ShiftOp::Sll(32))),
        });
        self.ops.push(DeriveOp::PackTagRoot0 { dst: w1, root0: root[0] });
        out[1] = w1;
        // Words 2..7: `(root[k] >> 32) ^ (root[k + 1] << 32)` for `k = 0..5`.
        for k in 0..5 {
            let wk = self.alloc();
            self.entries.push(BitAndEntry {
                a: WordLin::zero(),
                b: WordLin::zero(),
                c: WordLin::word(wk)
                    .xor_with(&WordLin::shifted(root[k], ShiftOp::Srl(32)))
                    .xor_with(&WordLin::shifted(root[k + 1], ShiftOp::Sll(32))),
            });
            self.ops.push(DeriveOp::PackShift32 { dst: wk, lo_src: root[k], hi_src: root[k + 1] });
            out[2 + k] = wk;
        }
        // Word 7: bytes 56..60 = root[5]>>32, bytes 60..62 = root[6]<<32, bytes 62..64 = idx<<48.
        let w7 = self.alloc();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(w7)
                .xor_with(&WordLin::shifted(root[5], ShiftOp::Srl(32)))
                .xor_with(&WordLin::shifted(root[6], ShiftOp::Sll(32)))
                .xor_with(&WordLin::shifted(next_free_idx, ShiftOp::Sll(48))),
        });
        self.ops.push(DeriveOp::PackRootTailIdx {
            dst: w7,
            r5: root[5],
            r6: root[6],
            idx: next_free_idx,
        });
        out[7] = w7;
        // Word 8: bytes 64..70 = idx>>16 (upper 16 bits strictly zero).
        let w8 = self.alloc();
        self.entries.push(BitAndEntry {
            a: WordLin::zero(),
            b: WordLin::zero(),
            c: WordLin::word(w8).xor_with(&WordLin::shifted(next_free_idx, ShiftOp::Srl(16))),
        });
        self.ops.push(DeriveOp::ShiftRight16 { dst: w8, src: next_free_idx });
        out[8] = w8;
        out
    }

    fn finish(self) -> (WordSystem, Vec<DeriveOp>) {
        (WordSystem::from_entries(self.next_word, self.entries), self.ops)
    }
}

// ------------------------------------------------------------------------------------------------
// Batch-Logic, Merkle-Step, and Keccak-Bridge Systems
// ------------------------------------------------------------------------------------------------

struct UpdatePortWords {
    en: usize,
    tuple: Vec<usize>,
}

struct BatchLogicSystem {
    sys: WordSystem,
    ops: Vec<DeriveOp>,
    w_pre_state_digest: [usize; 7],
    w_post_state_digest: [usize; 7],
    w_pre_state_msg: [usize; 9],
    w_post_state_msg: [usize; 9],
    w_pre_root: [usize; 7],
    w_post_root: [usize; 7],
    w_pre_next_free: usize,
    w_post_next_free: usize,
    w_nfs: Vec<[usize; 7]>,
    w_run_slot: Vec<usize>,
    w_run_lo: Vec<[usize; 7]>,
    w_run_hi: Vec<[usize; 7]>,
    w_update_new_roots: Vec<[usize; 7]>,
    update_ports: Vec<UpdatePortWords>,
}

fn build_batch_logic_system(depth: usize, run_lengths: &[usize]) -> BatchLogicSystem {
    let mut b = CircuitBuilder::new();
    let w_one = b.alloc_const(1);
    let w_zero = b.alloc_const(0);
    let w_zero_digest = [w_zero; 7];

    let w_pre_state_digest = b.alloc_digest50();
    let w_post_state_digest = b.alloc_digest50();
    let w_pre_root = b.alloc_digest50();
    let w_post_root = b.alloc_digest50();
    let w_pre_next_free = b.alloc();
    let w_post_next_free = b.alloc();
    b.assert_low_bits(w_pre_next_free, depth);
    b.assert_le_u64_const(w_post_next_free, 1u64 << depth);
    let w_pre_state_msg = b.pack_nft_state_msg(w_pre_root, w_pre_next_free);
    let w_post_state_msg = b.pack_nft_state_msg(w_post_root, w_post_next_free);

    let total_nfs: usize = run_lengths.iter().sum();
    let mut w_nfs = Vec::with_capacity(total_nfs);
    for _ in 0..total_nfs {
        w_nfs.push(b.alloc_digest50());
    }

    let mut w_run_slot = Vec::with_capacity(run_lengths.len());
    let mut w_run_lo = Vec::with_capacity(run_lengths.len());
    let mut w_run_hi = Vec::with_capacity(run_lengths.len());
    let mut w_update_new_roots = Vec::with_capacity(run_lengths.len() + total_nfs);
    let mut update_ports = Vec::with_capacity(run_lengths.len() + total_nfs);

    let mut cur_root = w_pre_root;
    let mut cur_tail = w_pre_next_free;
    let mut nf_cursor = 0usize;

    let push_update = |idx: usize,
                       old_lo: [usize; 7],
                       old_hi: [usize; 7],
                       new_lo: [usize; 7],
                       new_hi: [usize; 7],
                       old_root: [usize; 7],
                       new_root: [usize; 7],
                       ports: &mut Vec<UpdatePortWords>| {
        let mut tuple = Vec::with_capacity(43);
        tuple.push(idx);
        tuple.extend_from_slice(&old_lo);
        tuple.extend_from_slice(&old_hi);
        tuple.extend_from_slice(&new_lo);
        tuple.extend_from_slice(&new_hi);
        tuple.extend_from_slice(&old_root);
        tuple.extend_from_slice(&new_root);
        ports.push(UpdatePortWords { en: w_one, tuple });
    };

    for (r_idx, &m_r) in run_lengths.iter().enumerate() {
        let slot = b.alloc();
        b.assert_low_bits(slot, depth);
        b.assert_lt_u64(slot, w_pre_next_free);
        let lo = b.alloc_digest50();
        let hi = b.alloc_digest50();

        // Enforce `hi_{r-1} <= lo_r` across runs (guarantees strictly disjoint gaps & sorted nfs).
        if r_idx > 0 {
            b.assert_le_digest50(w_run_hi[r_idx - 1], lo);
        }
        // Enforce `lo < nf_0 < nf_1 < ... < nf_{m_r - 1} < hi`.
        b.assert_lt_digest50(lo, w_nfs[nf_cursor]);
        for k in 0..(m_r - 1) {
            b.assert_lt_digest50(w_nfs[nf_cursor + k], w_nfs[nf_cursor + k + 1]);
        }
        b.assert_lt_digest50(w_nfs[nf_cursor + m_r - 1], hi);

        w_run_slot.push(slot);
        w_run_lo.push(lo);
        w_run_hi.push(hi);

        // 1. In-place slot update `(lo, hi) -> (lo, nf_0)` at `slot`.
        let next_root = b.alloc_digest50();
        push_update(slot, lo, hi, lo, w_nfs[nf_cursor], cur_root, next_root, &mut update_ports);
        w_update_new_roots.push(next_root);
        cur_root = next_root;

        // 2. Monotonic tail appends `EMPTY -> (nf_k, nf_{k+1})` (and `(nf_{m-1}, hi)`) at `cur_tail`.
        for k in 0..m_r {
            let new_lo = w_nfs[nf_cursor + k];
            let new_hi = if k + 1 < m_r { w_nfs[nf_cursor + k + 1] } else { hi };
            let next_root = b.alloc_digest50();
            push_update(
                cur_tail,
                w_zero_digest,
                w_zero_digest,
                new_lo,
                new_hi,
                cur_root,
                next_root,
                &mut update_ports,
            );
            w_update_new_roots.push(next_root);
            cur_root = next_root;
            cur_tail = b.add64_const(cur_tail, 1);
        }

        nf_cursor += m_r;
    }

    b.assert_eq_digest50(cur_root, w_post_root);
    b.assert_eq(cur_tail, w_post_next_free);

    let (sys, ops) = b.finish();
    BatchLogicSystem {
        sys,
        ops,
        w_pre_state_digest,
        w_post_state_digest,
        w_pre_state_msg,
        w_post_state_msg,
        w_pre_root,
        w_post_root,
        w_pre_next_free,
        w_post_next_free,
        w_nfs,
        w_run_slot,
        w_run_lo,
        w_run_hi,
        w_update_new_roots,
        update_ports,
    }
}

struct MerkleStepSystem {
    sys: WordSystem,
    ops: Vec<DeriveOp>,
    w_en: usize,
    w_idx: usize,
    w_old_lo: [usize; 7],
    w_old_hi: [usize; 7],
    w_new_lo: [usize; 7],
    w_new_hi: [usize; 7],
    w_old_root: [usize; 7],
    w_new_root: [usize; 7],
    w_old_leaf_h: [usize; 7],
    w_new_leaf_h: [usize; 7],
    w_sibs: Vec<[usize; 7]>,
    w_old_parents: Vec<[usize; 7]>,
    w_new_parents: Vec<[usize; 7]>,
    update_recv_tuple: Vec<usize>,
    /// Each hash emission port tuple: `[dom_word, p[0..13], out[0..7]]` (21 words).
    hash_emit_tuples: Vec<Vec<usize>>,
}

fn build_merkle_step_system(depth: usize) -> MerkleStepSystem {
    let mut b = CircuitBuilder::new();
    let w_en = b.alloc();
    b.assert_bool(w_en);
    let w_dom_leaf = b.alloc_const(DOMAIN_LEAF as u64);
    let w_dom_node = b.alloc_const(DOMAIN_NODE as u64);

    let w_idx = b.alloc();
    b.assert_low_bits(w_idx, depth);
    let w_old_lo = b.alloc_digest50();
    let w_old_hi = b.alloc_digest50();
    let w_new_lo = b.alloc_digest50();
    let w_new_hi = b.alloc_digest50();
    let w_old_root = b.alloc_digest50();
    let w_new_root = b.alloc_digest50();

    let w_old_leaf_h = b.alloc_digest50();
    let w_new_leaf_h = b.alloc_digest50();
    let p_old_leaf = b.pack_two_digests(w_old_lo, w_old_hi);
    let p_new_leaf = b.pack_two_digests(w_new_lo, w_new_hi);

    let mut hash_emit_tuples = Vec::with_capacity(2 + 2 * depth);
    let make_hash_tuple = |dom: usize, p: [usize; 13], out: [usize; 7]| -> Vec<usize> {
        let mut t = Vec::with_capacity(21);
        t.push(dom);
        t.extend_from_slice(&p);
        t.extend_from_slice(&out);
        t
    };
    hash_emit_tuples.push(make_hash_tuple(w_dom_leaf, p_old_leaf, w_old_leaf_h));
    hash_emit_tuples.push(make_hash_tuple(w_dom_leaf, p_new_leaf, w_new_leaf_h));

    let mut w_sibs = Vec::with_capacity(depth);
    let mut w_old_parents = Vec::with_capacity(depth);
    let mut w_new_parents = Vec::with_capacity(depth);
    let mut old_cur = w_old_leaf_h;
    let mut new_cur = w_new_leaf_h;

    for level in 0..depth {
        let sib = b.alloc_digest50();
        let bit = b.extract_bit(w_idx, level as u8);
        let mask = b.bit0_to_mask(bit);

        let old_l: [usize; 7] = core::array::from_fn(|k| b.mux(mask, sib[k], old_cur[k]));
        let old_r: [usize; 7] = core::array::from_fn(|k| b.mux(mask, old_cur[k], sib[k]));
        let new_l: [usize; 7] = core::array::from_fn(|k| b.mux(mask, sib[k], new_cur[k]));
        let new_r: [usize; 7] = core::array::from_fn(|k| b.mux(mask, new_cur[k], sib[k]));

        let p_old_node = b.pack_two_digests(old_l, old_r);
        let p_new_node = b.pack_two_digests(new_l, new_r);
        let old_parent = b.alloc_digest50();
        let new_parent = b.alloc_digest50();

        hash_emit_tuples.push(make_hash_tuple(w_dom_node, p_old_node, old_parent));
        hash_emit_tuples.push(make_hash_tuple(w_dom_node, p_new_node, new_parent));

        w_sibs.push(sib);
        w_old_parents.push(old_parent);
        w_new_parents.push(new_parent);
        old_cur = old_parent;
        new_cur = new_parent;
    }

    b.assert_eq_digest50(old_cur, w_old_root);
    b.assert_eq_digest50(new_cur, w_new_root);

    let mut update_recv_tuple = Vec::with_capacity(43);
    update_recv_tuple.push(w_idx);
    update_recv_tuple.extend_from_slice(&w_old_lo);
    update_recv_tuple.extend_from_slice(&w_old_hi);
    update_recv_tuple.extend_from_slice(&w_new_lo);
    update_recv_tuple.extend_from_slice(&w_new_hi);
    update_recv_tuple.extend_from_slice(&w_old_root);
    update_recv_tuple.extend_from_slice(&w_new_root);

    let (sys, ops) = b.finish();
    MerkleStepSystem {
        sys,
        ops,
        w_en,
        w_idx,
        w_old_lo,
        w_old_hi,
        w_new_lo,
        w_new_hi,
        w_old_root,
        w_new_root,
        w_old_leaf_h,
        w_new_leaf_h,
        w_sibs,
        w_old_parents,
        w_new_parents,
        update_recv_tuple,
        hash_emit_tuples,
    }
}

/// 22-word bridge row `[en, dom, p[0..13], out[0..7]]` enforcing `en ∈ {0, 1}` and `dom == domain_byte`.
fn build_hash_bridge_system(domain_byte: u8) -> WordSystem {
    let mut sys = WordSystem::new(22);
    sys.push_lin(&WordLin::word(0), &WordLin::from_const(!1u64), &WordLin::zero());
    sys.push_lin(
        &WordLin::zero(),
        &WordLin::zero(),
        &WordLin::word(1).xor_with(&WordLin::from_const(domain_byte as u64)),
    );
    sys
}

fn bridge_tuple_words() -> [usize; 21] {
    core::array::from_fn(|k| 1 + k)
}

/// Coprocessor proofs for the Sorted-Gap Nullifier Tree embedded inside a `dsig-slab` table
/// (used both standalone via [`BatchInsertProof`] and composed directly inside `dsig-sheetpan`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GapNftCoProofs {
    pub batch_logic: WordAndProof,
    pub merkle_step: SimdWordAndProof,
    pub leaf_keccak: SpongeProof,
    pub leaf_bridge: SimdWordAndProof,
    pub node_keccak: SpongeProof,
    pub node_bridge: SimdWordAndProof,
    pub state_keccak: SpongeProof,
    pub update_chan: ChannelProof,
    pub hash_chan: ChannelProof,
}

/// Complete `dsig-slab` proof of a run-grouped batch nullifier insertion into [`SortedGapTree`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchInsertProof {
    /// Contiguous target-gap run lengths `m_0, ..., m_{R-1}` (all `>= 1`, summing to `nullifiers.len()`).
    pub run_lengths: Vec<usize>,
    pub opening: SlabOpening,
    pub co: GapNftCoProofs,
    pub wiring: WiringProof,
}

#[inline]
fn seg_name(prefix: &str, base: &str) -> String {
    if prefix.is_empty() {
        base.to_string()
    } else {
        format!("{prefix}{base}")
    }
}

/// Composable `dsig-slab` circuit plan for run-grouped Sorted-Gap Nullifier Tree transitions
/// (`pre_state_digest -> post_state_digest`).
pub struct GapNftPlan {
    depth: usize,
    batch: BatchLogicSystem,
    step: MerkleStepSystem,
    leaf_bridge_sys: WordSystem,
    node_bridge_sys: WordSystem,
    step_lane_vars: usize,
    leaf_log_inst: usize,
    node_log_inst: usize,
}

impl GapNftPlan {
    /// Build a composable Sorted-Gap Nullifier Tree plan for tree `depth` and positive `run_lengths`.
    pub fn new(depth: usize, run_lengths: &[usize]) -> Result<Self, GapNftError> {
        if depth == 0 || depth > MAX_TREE_DEPTH {
            return Err(GapNftError::InvalidDepth);
        }
        if run_lengths.is_empty() || run_lengths.contains(&0) {
            return Err(GapNftError::InvalidWitness(
                "run_lengths must be non-empty positive counts".into(),
            ));
        }
        let total_nfs: usize = run_lengths
            .iter()
            .try_fold(0usize, |acc, &m| acc.checked_add(m))
            .ok_or(GapNftError::TreeFull)?;
        if (total_nfs as u64) > (1u64 << depth) {
            return Err(GapNftError::TreeFull);
        }
        let num_updates = run_lengths.len() + total_nfs;
        let step_lane_vars = num_updates.next_power_of_two().trailing_zeros() as usize;
        let leaf_log_inst = (2 * num_updates).next_power_of_two().trailing_zeros() as usize;
        let node_log_inst = (2 * num_updates * depth).next_power_of_two().trailing_zeros() as usize;

        let batch = build_batch_logic_system(depth, run_lengths);
        let step = build_merkle_step_system(depth);
        let leaf_bridge_sys = build_hash_bridge_system(DOMAIN_LEAF);
        let node_bridge_sys = build_hash_bridge_system(DOMAIN_NODE);

        Ok(Self {
            depth,
            batch,
            step,
            leaf_bridge_sys,
            node_bridge_sys,
            step_lane_vars,
            leaf_log_inst,
            node_log_inst,
        })
    }

    /// Segment `(name, bit_vars)` entries required by this plan in a host `dsig-slab` [`Layout`].
    pub fn segment_specs(&self, prefix: &str) -> Vec<(String, usize)> {
        vec![
            (seg_name(prefix, "batch"), WordAndCo::segment_vars(&self.batch.sys)),
            (
                seg_name(prefix, "step"),
                SimdWordAndCo::segment_vars(&self.step.sys, self.step_lane_vars),
            ),
            (seg_name(prefix, "leaf_k"), KeccakCo::vars(1usize << self.leaf_log_inst)),
            (
                seg_name(prefix, "leaf_b"),
                SimdWordAndCo::segment_vars(&self.leaf_bridge_sys, self.leaf_log_inst),
            ),
            (seg_name(prefix, "node_k"), KeccakCo::vars(1usize << self.node_log_inst)),
            (
                seg_name(prefix, "node_b"),
                SimdWordAndCo::segment_vars(&self.node_bridge_sys, self.node_log_inst),
            ),
            (seg_name(prefix, "state_k"), KeccakCo::vars(2)),
        ]
    }

    /// Build a standalone `dsig-slab` [`Layout`] containing only this plan's segments.
    pub fn standalone_layout(&self) -> Result<Layout, GapNftError> {
        let specs = self.segment_specs("");
        let refs: Vec<(&str, usize)> = specs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        Layout::new(&refs).map_err(|e| GapNftError::Layout(format!("{e:?}")))
    }

    /// Bit position of word `word_idx` (`0..7`) of block nullifier `nf_idx` inside the committed
    /// `batch` segment, allowing host circuits (such as `dsig-sheetpan`) to wire block transactions
    /// directly onto the proved Sorted-Gap Nullifier Tree nullifiers.
    pub fn batch_nullifier_bit_position(
        &self,
        layout: &Layout,
        prefix: &str,
        nf_idx: usize,
        word_idx: usize,
    ) -> Result<usize, GapNftError> {
        if nf_idx >= self.batch.w_nfs.len() || word_idx >= 7 {
            return Err(GapNftError::Layout("nullifier or word index out of bounds".into()));
        }
        let batch_name = seg_name(prefix, "batch");
        let batch_co = WordAndCo::new(layout, &batch_name, &self.batch.sys)
            .map_err(|e| GapNftError::Layout(format!("batch co: {e:?}")))?;
        Ok(batch_co.bit_position(layout, self.batch.w_nfs[nf_idx][word_idx], 0))
    }

    fn build_channels(
        &self,
        layout: &Layout,
        prefix: &str,
    ) -> Result<(ChannelCo, ChannelCo), GapNftError> {
        let map_e = |e| GapNftError::Layout(format!("channel: {e:?}"));
        let seg_id = |base: &str| -> Result<SegId, GapNftError> {
            let n = seg_name(prefix, base);
            layout
                .id(&n)
                .ok_or_else(|| GapNftError::Layout(format!("missing segment {n}")))
        };
        let batch_seg = seg_id("batch")?;
        let step_seg = seg_id("step")?;
        let leaf_b_seg = seg_id("leaf_b")?;
        let node_b_seg = seg_id("node_b")?;

        let batch_wv = self.batch.sys.transparent_word_vars();
        let step_wv = self.step.sys.transparent_word_vars();
        let step_lanes = 1usize << self.step_lane_vars;
        let bridge_wv = self.leaf_bridge_sys.transparent_word_vars();

        let mut upd_emit = Vec::with_capacity(self.batch.update_ports.len());
        for up in &self.batch.update_ports {
            upd_emit.push(
                ChannelPort::from_word_layout(batch_seg, 1, batch_wv, up.en, 0, &up.tuple)
                    .map_err(map_e)?,
            );
        }
        let upd_recv = vec![
            ChannelPort::from_word_layout(
                step_seg,
                step_lanes,
                step_wv,
                self.step.w_en,
                0,
                &self.step.update_recv_tuple,
            )
            .map_err(map_e)?,
        ];
        let update_chan = ChannelCo::new(upd_emit, upd_recv).map_err(map_e)?;

        let mut hash_emit = Vec::with_capacity(self.step.hash_emit_tuples.len());
        for ht in &self.step.hash_emit_tuples {
            hash_emit.push(
                ChannelPort::from_word_layout(step_seg, step_lanes, step_wv, self.step.w_en, 0, ht)
                    .map_err(map_e)?,
            );
        }
        let bt = bridge_tuple_words();
        let hash_recv = vec![
            ChannelPort::from_word_layout(
                leaf_b_seg,
                1usize << self.leaf_log_inst,
                bridge_wv,
                0,
                0,
                &bt,
            )
            .map_err(map_e)?,
            ChannelPort::from_word_layout(
                node_b_seg,
                1usize << self.node_log_inst,
                bridge_wv,
                0,
                0,
                &bt,
            )
            .map_err(map_e)?,
        ];
        let hash_chan = ChannelCo::new(hash_emit, hash_recv).map_err(map_e)?;
        Ok((update_chan, hash_chan))
    }

    /// Append all Sorted-Gap Nullifier Tree public-statement pins, `NftStateDigest` sponge
    /// bindings, and Merkle leaf/node Keccak bridge constraints onto `w`.
    pub fn add_wiring(
        &self,
        layout: &Layout,
        prefix: &str,
        stmt: &BatchInsertStatement,
        w: &mut Wiring,
    ) -> Result<(), GapNftError> {
        let batch_name = seg_name(prefix, "batch");
        let batch_co = WordAndCo::new(layout, &batch_name, &self.batch.sys)
            .map_err(|e| GapNftError::Layout(format!("batch co: {e:?}")))?;
        let pin_digest = |w: &mut Wiring, word_ids: [usize; 7], d: &Digest50| {
            let vals = digest50_to_words(d);
            for k in 0..7 {
                w.fix_word(batch_co.bit_position(layout, word_ids[k], 0), vals[k], 64);
            }
        };
        // Pin ONLY the single 50 B `NftStateDigest` pre/post commitments and public nullifiers;
        // `(pre_root, pre_next_free_idx)` and `(post_root, post_next_free_idx)` are authenticated
        // in-circuit via `state_keccak`!
        pin_digest(w, self.batch.w_pre_state_digest, &stmt.pre_state_digest);
        pin_digest(w, self.batch.w_post_state_digest, &stmt.post_state_digest);
        for (word_ids, nf) in self.batch.w_nfs.iter().zip(&stmt.nullifiers) {
            pin_digest(w, *word_ids, nf);
        }

        // Wire `batch` packed 70-byte pre/post state preimages & digests directly to `state_k`.
        let state_k_name = seg_name(prefix, "state_k");
        let state_k_seg = layout
            .id(&state_k_name)
            .ok_or_else(|| GapNftError::Layout(format!("missing segment {state_k_name}")))?;
        let state_keccak = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            state_k_seg,
            2,
            NFT_STATE_MSG_BYTES,
            DOMAIN_NFT_STATE,
        )
        .map_err(|e| GapNftError::Layout(format!("state_k: {e:?}")))?;
        for (inst, msg_words, dig_words) in [
            (0usize, &self.batch.w_pre_state_msg, &self.batch.w_pre_state_digest),
            (1usize, &self.batch.w_post_state_msg, &self.batch.w_post_state_digest),
        ] {
            for j in 0..8 {
                w.equal_run(
                    batch_co.bit_position(layout, msg_words[j], 0),
                    state_keccak.bit_position(layout, inst, j * 64, false),
                    64,
                );
            }
            w.equal_run(
                batch_co.bit_position(layout, msg_words[8], 0),
                state_keccak.bit_position(layout, inst, 8 * 64, false),
                48,
            );
            w.fix_word(batch_co.bit_position(layout, msg_words[8], 48), 0, 16);

            for j in 0..6 {
                w.equal_run(
                    batch_co.bit_position(layout, dig_words[j], 0),
                    state_keccak.bit_position(layout, inst, j * 64, true),
                    64,
                );
            }
            w.equal_run(
                batch_co.bit_position(layout, dig_words[6], 0),
                state_keccak.bit_position(layout, inst, 6 * 64, true),
                16,
            );
            w.fix_word(batch_co.bit_position(layout, dig_words[6], 16), 0, 48);
        }

        let wire_bridge = |w: &mut Wiring,
                           k_base: &str,
                           b_base: &str,
                           b_sys: &WordSystem,
                           log_inst: usize,
                           domain: u8|
         -> Result<(), GapNftError> {
            let k_name = seg_name(prefix, k_base);
            let b_name = seg_name(prefix, b_base);
            let k_seg = layout
                .id(&k_name)
                .ok_or_else(|| GapNftError::Layout(format!("missing segment {k_name}")))?;
            let instances = 1usize << log_inst;
            let keccak =
                KeccakSponge1BlockCo::new(KeccakVariant::TurboShake12, k_seg, instances, 100, domain)
                    .map_err(|e| GapNftError::Layout(format!("keccak: {e:?}")))?;
            let bridge = SimdWordAndCo::new(layout, &b_name, b_sys, log_inst)
                .map_err(|e| GapNftError::Layout(format!("bridge {b_name}: {e:?}")))?;
            for i in 0..instances {
                // Input: 12 full u64 words + low 32 bits of word 12 = 100 bytes; high 32 bits = 0.
                for j in 0..12 {
                    w.equal_run(
                        bridge.bit_position(layout, i, 2 + j, 0),
                        keccak.bit_position(layout, i, j * 64, false),
                        64,
                    );
                }
                w.equal_run(
                    bridge.bit_position(layout, i, 14, 0),
                    keccak.bit_position(layout, i, 12 * 64, false),
                    32,
                );
                w.fix_word(bridge.bit_position(layout, i, 14, 32), 0, 32);

                // Output: 6 full u64 words + low 16 bits of word 6 = 50 bytes; high 48 bits = 0.
                for j in 0..6 {
                    w.equal_run(
                        bridge.bit_position(layout, i, 15 + j, 0),
                        keccak.bit_position(layout, i, j * 64, true),
                        64,
                    );
                }
                w.equal_run(
                    bridge.bit_position(layout, i, 21, 0),
                    keccak.bit_position(layout, i, 6 * 64, true),
                    16,
                );
                w.fix_word(bridge.bit_position(layout, i, 21, 16), 0, 48);
            }
            Ok(())
        };

        wire_bridge(w, "leaf_k", "leaf_b", &self.leaf_bridge_sys, self.leaf_log_inst, DOMAIN_LEAF)?;
        wire_bridge(w, "node_k", "node_b", &self.node_bridge_sys, self.node_log_inst, DOMAIN_NODE)?;
        Ok(())
    }

    /// Populate all Sorted-Gap Nullifier Tree witness segments inside `table_words`.
    pub fn fill_table(
        &self,
        layout: &Layout,
        prefix: &str,
        witness: &BatchInsertWitness,
        table_words: &mut [u64],
        enforce_honest_check: bool,
    ) -> Result<(), GapNftError> {
        let stmt = &witness.statement;
        if stmt.depth != self.depth {
            return Err(GapNftError::InvalidDepth);
        }
        if witness.runs.len() != self.batch.w_run_slot.len() {
            return Err(GapNftError::InvalidWitness("run count mismatch".into()));
        }
        if witness.updates.len() != self.batch.update_ports.len() {
            return Err(GapNftError::InvalidWitness("update count mismatch".into()));
        }
        if enforce_honest_check {
            if nft_state_digest(&witness.pre_root, witness.pre_next_free_idx)
                != stmt.pre_state_digest
            {
                return Err(GapNftError::InvalidWitness(
                    "pre_state_digest does not match (pre_root, pre_next_free_idx)".into(),
                ));
            }
            if nft_state_digest(&witness.post_root, witness.post_next_free_idx)
                != stmt.post_state_digest
            {
                return Err(GapNftError::InvalidWitness(
                    "post_state_digest does not match (post_root, post_next_free_idx)".into(),
                ));
            }
        }

        // 1. Fill `batch_logic` witness words.
        let batch_name = seg_name(prefix, "batch");
        let batch_co = WordAndCo::new(layout, &batch_name, &self.batch.sys)
            .map_err(|e| GapNftError::Prove(format!("batch co: {e:?}")))?;
        let mut batch_w = vec![0u64; self.batch.sys.word_count];
        fill_digest50(&mut batch_w, self.batch.w_pre_state_digest, &stmt.pre_state_digest);
        fill_digest50(&mut batch_w, self.batch.w_post_state_digest, &stmt.post_state_digest);
        fill_digest50(&mut batch_w, self.batch.w_pre_root, &witness.pre_root);
        fill_digest50(&mut batch_w, self.batch.w_post_root, &witness.post_root);
        batch_w[self.batch.w_pre_next_free] = witness.pre_next_free_idx;
        batch_w[self.batch.w_post_next_free] = witness.post_next_free_idx;
        for (ids, nf) in self.batch.w_nfs.iter().zip(&stmt.nullifiers) {
            fill_digest50(&mut batch_w, *ids, nf);
        }
        for (r_idx, run) in witness.runs.iter().enumerate() {
            batch_w[self.batch.w_run_slot[r_idx]] = run.slot;
            fill_digest50(&mut batch_w, self.batch.w_run_lo[r_idx], &run.pre_leaf.lo);
            fill_digest50(&mut batch_w, self.batch.w_run_hi[r_idx], &run.pre_leaf.hi);
        }
        for (u_idx, upd) in witness.updates.iter().enumerate() {
            fill_digest50(&mut batch_w, self.batch.w_update_new_roots[u_idx], &upd.new_root);
        }
        eval_derive_ops(&self.batch.ops, &mut batch_w);
        if enforce_honest_check && !self.batch.sys.eval_check(&batch_w) {
            return Err(GapNftError::InvalidWitness(
                "batch_logic constraints not satisfied".into(),
            ));
        }
        batch_co.fill(layout, &batch_w, table_words);

        // 2. Fill `merkle_step` SIMD lanes and collect all leaf & node Keccak invocations.
        let step_name = seg_name(prefix, "step");
        let step_co = SimdWordAndCo::new(layout, &step_name, &self.step.sys, self.step_lane_vars)
            .map_err(|e| GapNftError::Prove(format!("step co: {e:?}")))?;
        let step_lanes = 1usize << self.step_lane_vars;
        let mut step_lane_witnesses: Vec<Vec<u64>> = Vec::with_capacity(step_lanes);
        let mut leaf_hashes_io: Vec<(Digest50, Digest50, Digest50)> =
            Vec::with_capacity(2 * witness.updates.len());
        let mut node_hashes_io: Vec<(Digest50, Digest50, Digest50)> =
            Vec::with_capacity(2 * witness.updates.len() * stmt.depth);

        for l in 0..step_lanes {
            let mut lw = vec![0u64; self.step.sys.word_count];
            if l < witness.updates.len() {
                let upd = &witness.updates[l];
                if upd.siblings.len() != stmt.depth {
                    return Err(GapNftError::InvalidWitness(
                        "sibling path length != depth".into(),
                    ));
                }
                lw[self.step.w_en] = 1;
                lw[self.step.w_idx] = upd.idx;
                fill_digest50(&mut lw, self.step.w_old_lo, &upd.old_leaf.lo);
                fill_digest50(&mut lw, self.step.w_old_hi, &upd.old_leaf.hi);
                fill_digest50(&mut lw, self.step.w_new_lo, &upd.new_leaf.lo);
                fill_digest50(&mut lw, self.step.w_new_hi, &upd.new_leaf.hi);
                fill_digest50(&mut lw, self.step.w_old_root, &upd.old_root);
                fill_digest50(&mut lw, self.step.w_new_root, &upd.new_root);

                let old_lh = upd.old_leaf.hash();
                let new_lh = upd.new_leaf.hash();
                fill_digest50(&mut lw, self.step.w_old_leaf_h, &old_lh);
                fill_digest50(&mut lw, self.step.w_new_leaf_h, &new_lh);
                leaf_hashes_io.push((upd.old_leaf.lo, upd.old_leaf.hi, old_lh));
                leaf_hashes_io.push((upd.new_leaf.lo, upd.new_leaf.hi, new_lh));

                let mut old_cur = old_lh;
                let mut new_cur = new_lh;
                for level in 0..stmt.depth {
                    let sib = upd.siblings[level];
                    fill_digest50(&mut lw, self.step.w_sibs[level], &sib);
                    let is_right = ((upd.idx >> level) & 1) == 1;
                    let (ol, or) = if is_right { (sib, old_cur) } else { (old_cur, sib) };
                    let (nl, nr) = if is_right { (sib, new_cur) } else { (new_cur, sib) };
                    let old_p = hash_merkle_node(&ol, &or);
                    let new_p = hash_merkle_node(&nl, &nr);
                    fill_digest50(&mut lw, self.step.w_old_parents[level], &old_p);
                    fill_digest50(&mut lw, self.step.w_new_parents[level], &new_p);
                    node_hashes_io.push((ol, or, old_p));
                    node_hashes_io.push((nl, nr, new_p));
                    old_cur = old_p;
                    new_cur = new_p;
                }
            }
            eval_derive_ops(&self.step.ops, &mut lw);
            if enforce_honest_check && !self.step.sys.eval_check(&lw) {
                return Err(GapNftError::InvalidWitness(format!(
                    "merkle_step lane {l} constraints not satisfied"
                )));
            }
            step_lane_witnesses.push(lw);
        }
        step_co.fill(layout, &step_lane_witnesses, table_words);

        // 3. Fill `leaf_keccak` + `leaf_bridge`, `node_keccak` + `node_bridge`, and `state_keccak`.
        let leaf_k_seg = layout
            .id(&seg_name(prefix, "leaf_k"))
            .ok_or_else(|| GapNftError::Prove("missing leaf_k segment".into()))?;
        let node_k_seg = layout
            .id(&seg_name(prefix, "node_k"))
            .ok_or_else(|| GapNftError::Prove("missing node_k segment".into()))?;
        let state_k_seg = layout
            .id(&seg_name(prefix, "state_k"))
            .ok_or_else(|| GapNftError::Prove("missing state_k segment".into()))?;
        fill_keccak_pair(
            layout,
            leaf_k_seg,
            &seg_name(prefix, "leaf_b"),
            &self.leaf_bridge_sys,
            self.leaf_log_inst,
            DOMAIN_LEAF,
            &leaf_hashes_io,
            table_words,
        )?;
        fill_keccak_pair(
            layout,
            node_k_seg,
            &seg_name(prefix, "node_b"),
            &self.node_bridge_sys,
            self.node_log_inst,
            DOMAIN_NODE,
            &node_hashes_io,
            table_words,
        )?;

        let state_keccak = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            state_k_seg,
            2,
            NFT_STATE_MSG_BYTES,
            DOMAIN_NFT_STATE,
        )
        .map_err(|e| GapNftError::Prove(format!("state_k: {e:?}")))?;
        let pre_msg = encode_nft_state_msg(&witness.pre_root, witness.pre_next_free_idx).to_vec();
        let post_msg = encode_nft_state_msg(&witness.post_root, witness.post_next_free_idx).to_vec();
        state_keccak.fill(layout, &[pre_msg, post_msg], table_words);
        Ok(())
    }

    /// Run all Sorted-Gap Nullifier Tree coprocessor provers on an active [`SlabProver`].
    pub fn prove_coprocessors(
        &self,
        layout: &Layout,
        prefix: &str,
        sp: &mut SlabProver,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<GapNftCoProofs, GapNftError> {
        let batch_co = WordAndCo::new(layout, &seg_name(prefix, "batch"), &self.batch.sys)
            .map_err(|e| GapNftError::Prove(format!("batch co: {e:?}")))?;
        let step_co = SimdWordAndCo::new(
            layout,
            &seg_name(prefix, "step"),
            &self.step.sys,
            self.step_lane_vars,
        )
        .map_err(|e| GapNftError::Prove(format!("step co: {e:?}")))?;
        let leaf_k_co = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            layout.id(&seg_name(prefix, "leaf_k")).unwrap(),
            1usize << self.leaf_log_inst,
            100,
            DOMAIN_LEAF,
        )
        .map_err(|e| GapNftError::Prove(format!("leaf_k: {e:?}")))?;
        let leaf_b_co = SimdWordAndCo::new(
            layout,
            &seg_name(prefix, "leaf_b"),
            &self.leaf_bridge_sys,
            self.leaf_log_inst,
        )
        .map_err(|e| GapNftError::Prove(format!("leaf_b: {e:?}")))?;
        let node_k_co = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            layout.id(&seg_name(prefix, "node_k")).unwrap(),
            1usize << self.node_log_inst,
            100,
            DOMAIN_NODE,
        )
        .map_err(|e| GapNftError::Prove(format!("node_k: {e:?}")))?;
        let node_b_co = SimdWordAndCo::new(
            layout,
            &seg_name(prefix, "node_b"),
            &self.node_bridge_sys,
            self.node_log_inst,
        )
        .map_err(|e| GapNftError::Prove(format!("node_b: {e:?}")))?;
        let state_k_co = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            layout.id(&seg_name(prefix, "state_k")).unwrap(),
            2,
            NFT_STATE_MSG_BYTES,
            DOMAIN_NFT_STATE,
        )
        .map_err(|e| GapNftError::Prove(format!("state_k: {e:?}")))?;
        let (update_chan, hash_chan) = self.build_channels(layout, prefix)?;

        let batch_logic =
            sp.run(&batch_co, rng, t).map_err(|e| GapNftError::Prove(format!("batch: {e:?}")))?;
        let merkle_step =
            sp.run(&step_co, rng, t).map_err(|e| GapNftError::Prove(format!("step: {e:?}")))?;
        let leaf_keccak =
            sp.run(&leaf_k_co, rng, t).map_err(|e| GapNftError::Prove(format!("leaf_k: {e:?}")))?;
        let leaf_bridge =
            sp.run(&leaf_b_co, rng, t).map_err(|e| GapNftError::Prove(format!("leaf_b: {e:?}")))?;
        let node_keccak =
            sp.run(&node_k_co, rng, t).map_err(|e| GapNftError::Prove(format!("node_k: {e:?}")))?;
        let node_bridge =
            sp.run(&node_b_co, rng, t).map_err(|e| GapNftError::Prove(format!("node_b: {e:?}")))?;
        let state_keccak = sp
            .run(&state_k_co, rng, t)
            .map_err(|e| GapNftError::Prove(format!("state_k: {e:?}")))?;
        let update_chan_p = sp
            .run(&update_chan, rng, t)
            .map_err(|e| GapNftError::Prove(format!("update_chan: {e:?}")))?;
        let hash_chan_p = sp
            .run(&hash_chan, rng, t)
            .map_err(|e| GapNftError::Prove(format!("hash_chan: {e:?}")))?;

        Ok(GapNftCoProofs {
            batch_logic,
            merkle_step,
            leaf_keccak,
            leaf_bridge,
            node_keccak,
            node_bridge,
            state_keccak,
            update_chan: update_chan_p,
            hash_chan: hash_chan_p,
        })
    }

    /// Run all Sorted-Gap Nullifier Tree coprocessor verifiers on an active [`SlabVerifier`].
    pub fn verify_coprocessors(
        &self,
        layout: &Layout,
        prefix: &str,
        sv: &mut SlabVerifier,
        proofs: &GapNftCoProofs,
        t: &mut BinTranscript,
    ) -> Result<(), GapNftError> {
        let batch_co = WordAndCo::new(layout, &seg_name(prefix, "batch"), &self.batch.sys)
            .map_err(|e| GapNftError::Verify(format!("batch co: {e:?}")))?;
        let step_co = SimdWordAndCo::new(
            layout,
            &seg_name(prefix, "step"),
            &self.step.sys,
            self.step_lane_vars,
        )
        .map_err(|e| GapNftError::Verify(format!("step co: {e:?}")))?;
        let leaf_k_co = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            layout.id(&seg_name(prefix, "leaf_k")).unwrap(),
            1usize << self.leaf_log_inst,
            100,
            DOMAIN_LEAF,
        )
        .map_err(|e| GapNftError::Verify(format!("leaf_k: {e:?}")))?;
        let leaf_b_co = SimdWordAndCo::new(
            layout,
            &seg_name(prefix, "leaf_b"),
            &self.leaf_bridge_sys,
            self.leaf_log_inst,
        )
        .map_err(|e| GapNftError::Verify(format!("leaf_b: {e:?}")))?;
        let node_k_co = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            layout.id(&seg_name(prefix, "node_k")).unwrap(),
            1usize << self.node_log_inst,
            100,
            DOMAIN_NODE,
        )
        .map_err(|e| GapNftError::Verify(format!("node_k: {e:?}")))?;
        let node_b_co = SimdWordAndCo::new(
            layout,
            &seg_name(prefix, "node_b"),
            &self.node_bridge_sys,
            self.node_log_inst,
        )
        .map_err(|e| GapNftError::Verify(format!("node_b: {e:?}")))?;
        let state_k_co = KeccakSponge1BlockCo::new(
            KeccakVariant::TurboShake12,
            layout.id(&seg_name(prefix, "state_k")).unwrap(),
            2,
            NFT_STATE_MSG_BYTES,
            DOMAIN_NFT_STATE,
        )
        .map_err(|e| GapNftError::Verify(format!("state_k: {e:?}")))?;
        let (update_chan, hash_chan) = self.build_channels(layout, prefix)?;

        sv.run(&batch_co, &proofs.batch_logic, t)
            .map_err(|e| GapNftError::Verify(format!("batch: {e:?}")))?;
        sv.run(&step_co, &proofs.merkle_step, t)
            .map_err(|e| GapNftError::Verify(format!("step: {e:?}")))?;
        sv.run(&leaf_k_co, &proofs.leaf_keccak, t)
            .map_err(|e| GapNftError::Verify(format!("leaf_k: {e:?}")))?;
        sv.run(&leaf_b_co, &proofs.leaf_bridge, t)
            .map_err(|e| GapNftError::Verify(format!("leaf_b: {e:?}")))?;
        sv.run(&node_k_co, &proofs.node_keccak, t)
            .map_err(|e| GapNftError::Verify(format!("node_k: {e:?}")))?;
        sv.run(&node_b_co, &proofs.node_bridge, t)
            .map_err(|e| GapNftError::Verify(format!("node_b: {e:?}")))?;
        sv.run(&state_k_co, &proofs.state_keccak, t)
            .map_err(|e| GapNftError::Verify(format!("state_k: {e:?}")))?;
        sv.run(&update_chan, &proofs.update_chan, t)
            .map_err(|e| GapNftError::Verify(format!("update_chan: {e:?}")))?;
        sv.run(&hash_chan, &proofs.hash_chan, t)
            .map_err(|e| GapNftError::Verify(format!("hash_chan: {e:?}")))?;
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn fill_keccak_pair(
    layout: &Layout,
    k_seg: SegId,
    b_name: &str,
    b_sys: &WordSystem,
    log_inst: usize,
    domain: u8,
    ios: &[(Digest50, Digest50, Digest50)],
    table_words: &mut [u64],
) -> Result<(), GapNftError> {
    let instances = 1usize << log_inst;
    let keccak = KeccakSponge1BlockCo::new(KeccakVariant::TurboShake12, k_seg, instances, 100, domain)
        .map_err(|e| GapNftError::Prove(format!("keccak: {e:?}")))?;
    let bridge = SimdWordAndCo::new(layout, b_name, b_sys, log_inst)
        .map_err(|e| GapNftError::Prove(format!("bridge {b_name}: {e:?}")))?;
    let zero_out = if domain == DOMAIN_LEAF {
        GapLeaf::EMPTY.hash()
    } else {
        hash_merkle_node(&KEY_MIN, &KEY_MIN)
    };
    let mut msgs: Vec<Vec<u8>> = Vec::with_capacity(instances);
    let mut lanes: Vec<Vec<u64>> = Vec::with_capacity(instances);
    for i in 0..instances {
        let (en, a, b_val, out) = if i < ios.len() {
            (1u64, ios[i].0, ios[i].1, ios[i].2)
        } else {
            (0u64, KEY_MIN, KEY_MIN, zero_out)
        };
        let mut msg = Vec::with_capacity(100);
        msg.extend_from_slice(&a);
        msg.extend_from_slice(&b_val);
        msgs.push(msg);

        let mut lw = vec![0u64; 22];
        lw[0] = en;
        lw[1] = domain as u64;
        lw[2..15].copy_from_slice(&pack_two_digests_words(&a, &b_val));
        lw[15..22].copy_from_slice(&digest50_to_words(&out));
        lanes.push(lw);
    }
    keccak.fill(layout, &msgs, table_words);
    bridge.fill(layout, &lanes, table_words);
    Ok(())
}

fn fill_digest50(buf: &mut [u64], ids: [usize; 7], d: &Digest50) {
    let vals = digest50_to_words(d);
    for k in 0..7 {
        buf[ids[k]] = vals[k];
    }
}

/// Generate a complete `dsig-slab` proof (`WordAndCo` + `SimdWordAndCo` + `KeccakSponge1BlockCo` +
/// `ChannelCo` + `Wiring`) for a run-grouped sorted-gap nullifier batch insertion.
pub fn prove_batch_nullifier_insert(
    witness: &BatchInsertWitness,
    target: BinTarget,
    seed: [u8; 32],
) -> Result<BatchInsertProof, GapNftError> {
    prove_batch_nullifier_insert_inner(witness, target, seed, true)
}

fn prove_batch_nullifier_insert_inner(
    witness: &BatchInsertWitness,
    target: BinTarget,
    seed: [u8; 32],
    enforce_honest_check: bool,
) -> Result<BatchInsertProof, GapNftError> {
    let stmt = &witness.statement;
    let run_lengths: Vec<usize> = witness.runs.iter().map(|r| r.nullifiers.len()).collect();
    let total_nfs: usize = run_lengths.iter().sum();
    if total_nfs == 0 || total_nfs != stmt.nullifiers.len() {
        return Err(GapNftError::InvalidWitness(
            "run_lengths sum does not match statement nullifiers".into(),
        ));
    }
    if witness.updates.len() != witness.runs.len() + total_nfs {
        return Err(GapNftError::InvalidWitness("update count mismatch".into()));
    }

    let plan = GapNftPlan::new(stmt.depth, &run_lengths)?;
    let layout = plan.standalone_layout()?;
    let mut table_words = vec![0u64; layout.words()];
    plan.fill_table(&layout, "", witness, &mut table_words, enforce_honest_check)?;

    let mut wiring = Wiring::default();
    plan.add_wiring(&layout, "", stmt, &mut wiring)?;

    let mut rng = XofRng::from_seed(seed);
    let mut t = BinTranscript::new(PROTOCOL_GAP_NFT);
    let stmt_bytes = stmt.to_bytes(&run_lengths);
    let mut sp = SlabProver::commit(layout.clone(), table_words, target, &stmt_bytes, &mut t)
        .map_err(|e| GapNftError::Prove(format!("slab commit: {e:?}")))?;

    let co = plan.prove_coprocessors(&layout, "", &mut sp, &mut rng, &mut t)?;
    let wiring_p = sp
        .run(&wiring, &mut rng, &mut t)
        .map_err(|e| GapNftError::Prove(format!("wiring: {e:?}")))?;
    let opening = sp.open(&mut t).map_err(|e| GapNftError::Prove(format!("open: {e:?}")))?;

    Ok(BatchInsertProof {
        run_lengths,
        opening,
        co,
        wiring: wiring_p,
    })
}

/// Verify a `dsig-slab` proof of a run-grouped sorted-gap nullifier batch insertion against `stmt`.
pub fn verify_batch_nullifier_insert(
    stmt: &BatchInsertStatement,
    proof: &BatchInsertProof,
    target: BinTarget,
) -> Result<(), GapNftError> {
    if stmt.nullifiers.is_empty() {
        return Err(GapNftError::EmptyBatch);
    }
    let total_nfs: usize = proof.run_lengths.iter().sum();
    if total_nfs != stmt.nullifiers.len() || proof.run_lengths.contains(&0) {
        return Err(GapNftError::Verify(
            "run_lengths do not partition statement nullifiers".into(),
        ));
    }
    let plan = GapNftPlan::new(stmt.depth, &proof.run_lengths)?;
    let layout = plan.standalone_layout()?;
    let mut wiring = Wiring::default();
    plan.add_wiring(&layout, "", stmt, &mut wiring)?;

    let mut t = BinTranscript::new(PROTOCOL_GAP_NFT);
    let stmt_bytes = stmt.to_bytes(&proof.run_lengths);
    let mut sv = SlabVerifier::new(
        layout.clone(),
        &proof.opening.commitment,
        target,
        &stmt_bytes,
        &mut t,
    )
    .map_err(|e| GapNftError::Verify(format!("slab verifier init: {e:?}")))?;

    plan.verify_coprocessors(&layout, "", &mut sv, &proof.co, &mut t)?;
    sv.run(&wiring, &proof.wiring, &mut t)
        .map_err(|e| GapNftError::Verify(format!("wiring: {e:?}")))?;
    sv.finish(&proof.opening.pcs, &mut t)
        .map_err(|e| GapNftError::Verify(format!("opening: {e:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn single_insert_and_multi_insert_same_gap_four_nullifiers_verify_end_to_end() {
        let mut tree = SortedGapTree::new(4).unwrap();
        let genesis_root = tree.root();
        let genesis_state = tree.state_digest();
        assert_eq!(genesis_state, nft_state_digest(&genesis_root, 1));
        assert_ne!(
            genesis_state,
            nft_state_digest(&genesis_root, 2),
            "NftStateDigest must cryptographically bind next_free_idx"
        );

        // 1. Single insert into genesis gap `(0, MAX)` -> splits into `(0, 1000)` and `(1000, MAX)`.
        let nf_first = digest50_from_u64(1000);
        let wit1 = tree.apply_batch(&[nf_first]).unwrap();
        assert_eq!(wit1.runs.len(), 1);
        assert_eq!(wit1.updates.len(), 2); // 1 in-place + 1 append
        assert_eq!(wit1.pre_root, genesis_root);
        assert_eq!(wit1.pre_next_free_idx, 1);
        assert_eq!(wit1.post_next_free_idx, 2);
        assert_eq!(wit1.statement.pre_state_digest, genesis_state);
        assert_eq!(wit1.statement.post_state_digest, tree.state_digest());
        assert!(tree.contains_nullifier(&nf_first));

        let proof1 = prove_batch_nullifier_insert(&wit1, BinTarget::Classical128, [0x11; 32]).unwrap();
        verify_batch_nullifier_insert(&wit1.statement, &proof1, BinTarget::Classical128).unwrap();

        // 2. Multi-insert: m = 4 sorted nullifiers ALL landing inside the SAME pre-state gap `(1000, MAX)`!
        let mut hi_nf = digest50_from_u64(0x1234_5678);
        hi_nf[49] = 0x7F; // exercise top 400-bit limb too!
        let batch4 = [
            digest50_from_u64(1001),
            digest50_from_u64(2500),
            digest50_from_u64(999_999),
            hi_nf,
        ];
        let wit4 = tree.apply_batch(&batch4).unwrap();
        assert_eq!(wit4.runs.len(), 1, "all 4 nullifiers must group into ONE run on gap (1000, MAX)");
        assert_eq!(wit4.runs[0].slot, 1);
        assert_eq!(wit4.runs[0].nullifiers.len(), 4);
        assert_eq!(wit4.updates.len(), 5, "1 in-place update + 4 monotonic tail appends");
        assert_eq!(wit4.pre_next_free_idx, 2);
        assert_eq!(wit4.post_next_free_idx, 6);
        assert_eq!(wit4.statement.pre_state_digest, wit1.statement.post_state_digest);
        assert_eq!(wit4.statement.post_state_digest, tree.state_digest());

        // Verify post-state leaf table exact partition of (1000, MAX).
        assert_eq!(tree.leaf(1), GapLeaf { lo: nf_first, hi: batch4[0] });
        assert_eq!(tree.leaf(2), GapLeaf { lo: batch4[0], hi: batch4[1] });
        assert_eq!(tree.leaf(3), GapLeaf { lo: batch4[1], hi: batch4[2] });
        assert_eq!(tree.leaf(4), GapLeaf { lo: batch4[2], hi: batch4[3] });
        assert_eq!(tree.leaf(5), GapLeaf { lo: batch4[3], hi: KEY_MAX });

        let proof4 = prove_batch_nullifier_insert(&wit4, BinTarget::Classical128, [0x22; 32]).unwrap();
        verify_batch_nullifier_insert(&wit4.statement, &proof4, BinTarget::Classical128).unwrap();

        // 3. Multi-run batch spanning TWO different pre-state gaps `(0, 1000)` and `(2500, 999_999)`!
        let batch_multi_run = [
            digest50_from_u64(10),
            digest50_from_u64(500),
            digest50_from_u64(3000),
        ];
        let wit_mr = tree.apply_batch(&batch_multi_run).unwrap();
        assert_eq!(wit_mr.runs.len(), 2);
        assert_eq!(wit_mr.runs[0].nullifiers.len(), 2);
        assert_eq!(wit_mr.runs[1].nullifiers.len(), 1);
        assert_eq!(wit_mr.updates.len(), 5); // 2 in-place + 3 appends
        assert_eq!(wit_mr.statement.pre_state_digest, wit4.statement.post_state_digest);
        assert_eq!(wit_mr.statement.post_state_digest, tree.state_digest());
        let proof_mr = prove_batch_nullifier_insert(&wit_mr, BinTarget::Classical128, [0x33; 32]).unwrap();
        verify_batch_nullifier_insert(&wit_mr.statement, &proof_mr, BinTarget::Classical128).unwrap();

        // Wrong post_state_digest (or mismatched next_free_idx) rejected by verifier.
        let mut wrong_stmt = wit4.statement.clone();
        wrong_stmt.post_state_digest[0] ^= 1;
        assert!(verify_batch_nullifier_insert(&wrong_stmt, &proof4, BinTarget::Classical128).is_err());

        let mut wrong_idx_stmt = wit4.statement.clone();
        wrong_idx_stmt.post_state_digest = nft_state_digest(&wit4.post_root, wit4.post_next_free_idx + 1);
        assert!(
            verify_batch_nullifier_insert(&wrong_idx_stmt, &proof4, BinTarget::Classical128).is_err(),
            "forged next_free_idx inside post_state_digest MUST be rejected"
        );
    }

    #[test]
    fn adversarial_rejections_unconditional_hostile_prover_forgeries() {
        let mut tree = SortedGapTree::new(4).unwrap();
        let n5 = digest50_from_u64(5);
        let n10 = digest50_from_u64(10);
        let n20 = digest50_from_u64(20);
        let n30 = digest50_from_u64(30);
        tree.apply_batch(&[n10, n30]).unwrap();
        // Live leaves are now: slot 0 = (0, 10), slot 1 = (10, 30), slot 2 = (30, MAX); next_free = 3.

        // 1. Duplicate nullifier in-block (`nf_a == nf_b`) rejected by tree AND unconditionally by verifier!
        assert_eq!(tree.apply_batch(&[n20, n20]), Err(GapNftError::DuplicateNullifier));
        {
            let mut fake_tree = tree.clone();
            let pre_root = fake_tree.root();
            let sib0 = fake_tree.merkle_path(1);
            let upd0_new = GapLeaf { lo: n10, hi: n20 };
            fake_tree.leaves[1] = upd0_new;
            fake_tree.write_node_path(1, upd0_new.hash());
            let r1 = fake_tree.root();
            let sib1 = fake_tree.merkle_path(3);
            let upd1_new = GapLeaf { lo: n20, hi: n20 };
            fake_tree.leaves.push(upd1_new);
            fake_tree.write_node_path(3, upd1_new.hash());
            let r2 = fake_tree.root();
            let sib2 = fake_tree.merkle_path(4);
            let upd2_new = GapLeaf { lo: n20, hi: n30 };
            fake_tree.leaves.push(upd2_new);
            fake_tree.write_node_path(4, upd2_new.hash());
            let post_root = fake_tree.root();
            let forged_wit = BatchInsertWitness {
                statement: BatchInsertStatement {
                    depth: 4,
                    pre_state_digest: nft_state_digest(&pre_root, 3),
                    post_state_digest: nft_state_digest(&post_root, 5),
                    nullifiers: vec![n20, n20],
                },
                pre_root,
                post_root,
                pre_next_free_idx: 3,
                post_next_free_idx: 5,
                runs: vec![GapRun { slot: 1, pre_leaf: GapLeaf { lo: n10, hi: n30 }, nullifiers: vec![n20, n20] }],
                updates: vec![
                    SlotUpdateWitness { idx: 1, old_leaf: GapLeaf { lo: n10, hi: n30 }, new_leaf: upd0_new, siblings: sib0, old_root: pre_root, new_root: r1 },
                    SlotUpdateWitness { idx: 3, old_leaf: GapLeaf::EMPTY, new_leaf: upd1_new, siblings: sib1, old_root: r1, new_root: r2 },
                    SlotUpdateWitness { idx: 4, old_leaf: GapLeaf::EMPTY, new_leaf: upd2_new, siblings: sib2, old_root: r2, new_root: post_root },
                ],
            };
            assert!(
                prove_batch_nullifier_insert(&forged_wit, BinTarget::Classical128, [0x44; 32]).is_err(),
                "duplicate nullifier in-block MUST fail honest batch_logic strict < check"
            );
            let hp = prove_batch_nullifier_insert_inner(&forged_wit, BinTarget::Classical128, [0x44; 32], false)
                .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_wit.statement, &hp, BinTarget::Classical128).is_err(),
                "hostile duplicate nullifier proof MUST be unconditionally rejected by verifier"
            );
        }

        // 2. Already-spent nullifier (`nf == lo` or `nf == hi`) rejected unconditionally by verifier!
        assert_eq!(tree.apply_batch(&[n10]), Err(GapNftError::AlreadySpent));
        assert_eq!(tree.apply_batch(&[n30]), Err(GapNftError::AlreadySpent));
        for &(spent_nf, label) in &[(n10, "nf == lo"), (n30, "nf == hi")] {
            let mut fake_tree = tree.clone();
            let pre_root = fake_tree.root();
            let sib0 = fake_tree.merkle_path(1);
            let upd0_new = GapLeaf { lo: n10, hi: spent_nf };
            fake_tree.leaves[1] = upd0_new;
            fake_tree.write_node_path(1, upd0_new.hash());
            let r1 = fake_tree.root();
            let sib1 = fake_tree.merkle_path(3);
            let upd1_new = GapLeaf { lo: spent_nf, hi: n30 };
            fake_tree.leaves.push(upd1_new);
            fake_tree.write_node_path(3, upd1_new.hash());
            let post_root = fake_tree.root();
            let forged_wit = BatchInsertWitness {
                statement: BatchInsertStatement {
                    depth: 4,
                    pre_state_digest: nft_state_digest(&pre_root, 3),
                    post_state_digest: nft_state_digest(&post_root, 4),
                    nullifiers: vec![spent_nf],
                },
                pre_root,
                post_root,
                pre_next_free_idx: 3,
                post_next_free_idx: 4,
                runs: vec![GapRun { slot: 1, pre_leaf: GapLeaf { lo: n10, hi: n30 }, nullifiers: vec![spent_nf] }],
                updates: vec![
                    SlotUpdateWitness { idx: 1, old_leaf: GapLeaf { lo: n10, hi: n30 }, new_leaf: upd0_new, siblings: sib0, old_root: pre_root, new_root: r1 },
                    SlotUpdateWitness { idx: 3, old_leaf: GapLeaf::EMPTY, new_leaf: upd1_new, siblings: sib1, old_root: r1, new_root: post_root },
                ],
            };
            assert!(
                prove_batch_nullifier_insert(&forged_wit, BinTarget::Classical128, [0x45; 32]).is_err(),
                "already-spent boundary ({label}) MUST be rejected by honest strict < check"
            );
            let hp = prove_batch_nullifier_insert_inner(&forged_wit, BinTarget::Classical128, [0x45; 32], false)
                .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_wit.statement, &hp, BinTarget::Classical128).is_err(),
                "hostile already-spent boundary ({label}) proof MUST be unconditionally rejected by verifier"
            );
        }

        // 3. Wide-bracket non-adjacent gap forgery: try to re-spend `n10` by pretending slot 0 holds
        //    non-adjacent wide gap `(KEY_MIN, n30)` instead of `(KEY_MIN, n10)`.
        //    `batch_logic` ordering `0 < 10 < 30` passes, so ONLY Merkle auth catches the forgery!
        {
            let pre_root = tree.root();
            let wide_fake_leaf = GapLeaf { lo: KEY_MIN, hi: n30 };
            let sib0 = tree.merkle_path(0);
            let upd0_new = GapLeaf { lo: KEY_MIN, hi: n10 };
            let mut fake_tree = tree.clone();
            fake_tree.leaves[0] = upd0_new;
            fake_tree.write_node_path(0, upd0_new.hash());
            let r1 = fake_tree.root();
            let sib1 = fake_tree.merkle_path(3);
            let upd1_new = GapLeaf { lo: n10, hi: n30 };
            fake_tree.leaves.push(upd1_new);
            fake_tree.write_node_path(3, upd1_new.hash());
            let post_root = fake_tree.root();

            let forged_wide = BatchInsertWitness {
                statement: BatchInsertStatement {
                    depth: 4,
                    pre_state_digest: nft_state_digest(&pre_root, 3),
                    post_state_digest: nft_state_digest(&post_root, 4),
                    nullifiers: vec![n10],
                },
                pre_root,
                post_root,
                pre_next_free_idx: 3,
                post_next_free_idx: 4,
                runs: vec![GapRun { slot: 0, pre_leaf: wide_fake_leaf, nullifiers: vec![n10] }],
                updates: vec![
                    SlotUpdateWitness { idx: 0, old_leaf: wide_fake_leaf, new_leaf: upd0_new, siblings: sib0, old_root: pre_root, new_root: r1 },
                    SlotUpdateWitness { idx: 3, old_leaf: GapLeaf::EMPTY, new_leaf: upd1_new, siblings: sib1, old_root: r1, new_root: post_root },
                ],
            };
            assert!(
                prove_batch_nullifier_insert(&forged_wide, BinTarget::Classical128, [0x46; 32]).is_err(),
                "wide-bracket non-adjacent gap forgery MUST be rejected by honest prover check"
            );
            let hostile_proof =
                prove_batch_nullifier_insert_inner(&forged_wide, BinTarget::Classical128, [0x47; 32], false)
                    .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_wide.statement, &hostile_proof, BinTarget::Classical128)
                    .is_err(),
                "hostile wide-bracket non-adjacent gap proof MUST be unconditionally rejected by verifier"
            );
        }

        // 4. Multi-run cross-gap boundary forgery (`hi_{r-1} > lo_r`):
        //    Run 0 splits slot 1 `(10, 30)` with `n20`, and Run 1 splits slot 0 `(0, 10)` with `n5`.
        //    Every individual Merkle proof and per-run ordering (`10 < 20 < 30`, `0 < 5 < 10`) is
        //    valid, so ONLY the cross-run invariant `hi_0 <= lo_1` (`30 <= 0` false!) catches it!
        {
            let mut fake_tree = tree.clone();
            let pre_root = fake_tree.root();
            // Run 0: slot 1 `(10, 30) -> (10, 20)` + append slot 3 `(20, 30)`.
            let sib0 = fake_tree.merkle_path(1);
            let upd0_new = GapLeaf { lo: n10, hi: n20 };
            fake_tree.leaves[1] = upd0_new;
            fake_tree.write_node_path(1, upd0_new.hash());
            let r1 = fake_tree.root();
            let sib1 = fake_tree.merkle_path(3);
            let upd1_new = GapLeaf { lo: n20, hi: n30 };
            fake_tree.leaves.push(upd1_new);
            fake_tree.write_node_path(3, upd1_new.hash());
            let r2 = fake_tree.root();
            // Run 1: slot 0 `(0, 10) -> (0, 5)` + append slot 4 `(5, 10)` (violates `hi_0 = 30 <= lo_1 = 0`!).
            let sib2 = fake_tree.merkle_path(0);
            let upd2_new = GapLeaf { lo: KEY_MIN, hi: n5 };
            fake_tree.leaves[0] = upd2_new;
            fake_tree.write_node_path(0, upd2_new.hash());
            let r3 = fake_tree.root();
            let sib3 = fake_tree.merkle_path(4);
            let upd3_new = GapLeaf { lo: n5, hi: n10 };
            fake_tree.leaves.push(upd3_new);
            fake_tree.write_node_path(4, upd3_new.hash());
            let post_root = fake_tree.root();

            let forged_cross_gap = BatchInsertWitness {
                statement: BatchInsertStatement {
                    depth: 4,
                    pre_state_digest: nft_state_digest(&pre_root, 3),
                    post_state_digest: nft_state_digest(&post_root, 5),
                    nullifiers: vec![n20, n5],
                },
                pre_root,
                post_root,
                pre_next_free_idx: 3,
                post_next_free_idx: 5,
                runs: vec![
                    GapRun { slot: 1, pre_leaf: GapLeaf { lo: n10, hi: n30 }, nullifiers: vec![n20] },
                    GapRun { slot: 0, pre_leaf: GapLeaf { lo: KEY_MIN, hi: n10 }, nullifiers: vec![n5] },
                ],
                updates: vec![
                    SlotUpdateWitness { idx: 1, old_leaf: GapLeaf { lo: n10, hi: n30 }, new_leaf: upd0_new, siblings: sib0, old_root: pre_root, new_root: r1 },
                    SlotUpdateWitness { idx: 3, old_leaf: GapLeaf::EMPTY, new_leaf: upd1_new, siblings: sib1, old_root: r1, new_root: r2 },
                    SlotUpdateWitness { idx: 0, old_leaf: GapLeaf { lo: KEY_MIN, hi: n10 }, new_leaf: upd2_new, siblings: sib2, old_root: r2, new_root: r3 },
                    SlotUpdateWitness { idx: 4, old_leaf: GapLeaf::EMPTY, new_leaf: upd3_new, siblings: sib3, old_root: r3, new_root: post_root },
                ],
            };
            assert!(
                prove_batch_nullifier_insert(&forged_cross_gap, BinTarget::Classical128, [0x48; 32]).is_err(),
                "multi-run cross-gap boundary forgery (hi_0 > lo_1) MUST fail honest prover check"
            );
            let hp = prove_batch_nullifier_insert_inner(
                &forged_cross_gap,
                BinTarget::Classical128,
                [0x48; 32],
                false,
            )
            .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_cross_gap.statement, &hp, BinTarget::Classical128).is_err(),
                "hostile multi-run cross-gap boundary forgery (hi_0 > lo_1) MUST be unconditionally rejected by verifier"
            );
        }

        // 5. Forged `next_free_idx` smuggling against honest `NftStateDigest` commitment:
        //    prover claims honest `pre_state_digest = NftStateDigest(pre_root, 3)` while feeding
        //    forged witness `pre_next_free_idx = 4` (e.g. attempting to skip/corrupt monotonic tail).
        //    Caught unconditionally by `state_keccak` + `Wiring`!
        {
            let mut honest_tree = tree.clone();
            let honest_wit = honest_tree.apply_batch(&[n20]).unwrap();
            let mut forged_idx_wit = honest_wit.clone();
            // Claim `pre_next_free_idx = 4` -> `post_next_free_idx = 5` in witness while statement
            // still commits to the honest `pre_state_digest = NftStateDigest(pre_root, 3)`.
            let mut fake_tree = tree.clone();
            let pre_root = fake_tree.root();
            let sib0 = fake_tree.merkle_path(1);
            let upd0_new = GapLeaf { lo: n10, hi: n20 };
            fake_tree.leaves[1] = upd0_new;
            fake_tree.write_node_path(1, upd0_new.hash());
            let r1 = fake_tree.root();
            let sib1 = fake_tree.merkle_path(4);
            let upd1_new = GapLeaf { lo: n20, hi: n30 };
            fake_tree.write_node_path(4, upd1_new.hash());
            let post_root = fake_tree.root();
            forged_idx_wit.pre_root = pre_root;
            forged_idx_wit.post_root = post_root;
            forged_idx_wit.pre_next_free_idx = 4;
            forged_idx_wit.post_next_free_idx = 5;
            forged_idx_wit.statement.pre_state_digest = nft_state_digest(&pre_root, 3);
            forged_idx_wit.statement.post_state_digest = nft_state_digest(&post_root, 5);
            forged_idx_wit.updates = vec![
                SlotUpdateWitness { idx: 1, old_leaf: GapLeaf { lo: n10, hi: n30 }, new_leaf: upd0_new, siblings: sib0, old_root: pre_root, new_root: r1 },
                SlotUpdateWitness { idx: 4, old_leaf: GapLeaf::EMPTY, new_leaf: upd1_new, siblings: sib1, old_root: r1, new_root: post_root },
            ];
            assert!(
                prove_batch_nullifier_insert(&forged_idx_wit, BinTarget::Classical128, [0x49; 32]).is_err(),
                "forged pre_next_free_idx against honest pre_state_digest MUST fail honest check"
            );
            let hp = prove_batch_nullifier_insert_inner(
                &forged_idx_wit,
                BinTarget::Classical128,
                [0x49; 32],
                false,
            )
            .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_idx_wit.statement, &hp, BinTarget::Classical128).is_err(),
                "hostile forged next_free_idx proof MUST be unconditionally rejected by verifier"
            );
        }
    }
}

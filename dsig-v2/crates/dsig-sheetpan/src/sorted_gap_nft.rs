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
//! * **`dsig-slab` proof (`prove_batch_nullifier_insert` / `verify_batch_nullifier_insert`):** the
//!   word circuits are authored in Lean (`PanZk.Zkvm.SortedGapNftSlabEmit`) and pinned as `SLBC`
//!   bytes under `artifacts/sorted_gap_nft/`; this module only runs and links them.
//!   - `lane` (`SimdWordAndCo`, `gapLaneCircuit D`): one lane per slot update, a run's head (the
//!     in-place split) or an append. It checks canonical digests, `newLo < newHi`, the update
//!     shape of its kind, and the old and new Merkle paths of `idx` over one sibling path
//!     (`gapLane_sound`, `gapLane_merkle`).
//!   - `frame` (`WordAndCo`, `gapFrameCircuit`): the two packed `NFT_STATE_V1` messages.
//!   - `leaf_k` & `node_k` (`KeccakSponge1BlockCo(TurboShake12)`, 100-byte message,
//!     `DOMAIN_LEAF = 0x1A` and `DOMAIN_NODE = 0x1B`) behind the `gapBridgeCircuit` rows, and
//!     `state_k` for the two state digests.
//!   - `hash_chan` (`ChannelCo` with `OnePad_ν` ragged GKR): every leaf and node hash tuple a lane
//!     emits is received by a bridge row.
//!   - `Wiring`: the public statement, the update kinds, and the links between lanes that make
//!     them one run-grouped batch (see [`GapNftPlan`]).

use core::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::keccak::{
    DIGEST_BYTES, DOMAIN_LEAF, DOMAIN_NFT_STATE, DOMAIN_NODE, hash_leaf, hash_node, turboshake256,
};
use dsig_field::rng::XofRng;
use dsig_slab::channel::{ChannelCo, ChannelPort, ChannelProof};
use dsig_slab::keccak::{KeccakCo, KeccakSponge1BlockCo, SpongeProof, Variant as KeccakVariant};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use dsig_slab::word_ops::{SimdWordAndCo, SimdWordAndProof, WordAndCo, WordAndProof, WordSystem};
use dsig_slab::{Layout, SegId, SlabOpening, SlabProver, SlabVerifier};

pub use crate::stateless_gap::{
    DELTA_RING_CAPACITY, DeltaRing, DeltaRingEntry, GapBatchDelta, GapSplitRecord, GapWitness,
    MAX_SHARD_PREFIX_BITS, PrefixShardedGapAccumulator, PrefixShardedGapForest,
    StatelessGapAccumulator, StatelessGapError, VerifiedNonMembership, gap_root_48,
    shard_index_for_nf, verify_batch_witness_stateless,
};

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

pub use dsig_field::keccak::{cmp_digest50, digest50_from_u64, digest50_to_words};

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

/// Array ordering starts at byte zero. Gap bounds are little-endian integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LeDigest50(Digest50);

impl Ord for LeDigest50 {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_digest50(&self.0, &other.0)
    }
}

impl PartialOrd for LeDigest50 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Sparse `Digest50` `TurboShake12` Sorted-Gap Nullifier Tree of configurable depth `D`.
#[derive(Clone, Debug)]
pub struct SortedGapTree {
    depth: usize,
    leaves: Vec<GapLeaf>,
    // Splitting a gap keeps the head's lower bound and appends each new bound in slot order.
    by_lo: BTreeMap<LeDigest50, u64>,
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
            by_lo: BTreeMap::from([(LeDigest50(KEY_MIN), 0)]),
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

    /// Root of an empty subtree of height `depth` (all leaves `GapLeaf::EMPTY`).
    pub fn empty_subtree_hash(depth: usize) -> Digest50 {
        let mut h = GapLeaf::EMPTY.hash();
        for _ in 0..depth {
            h = hash_merkle_node(&h, &h);
        }
        h
    }

    /// Double the tree's capacity in place (`depth -> depth + 1`) by placing an empty subtree of
    /// height `depth` on the right (`root' = hash_merkle_node(root, empty[depth])`).
    ///
    /// Preserves all live leaves `0..next_free_idx` and `TailEmpty` on `[next_free_idx, 2^(depth+1))`
    /// (Lean `PanZk.Pool.GlobalNullifiers.growTree_preserves_honest`).
    pub fn grow(&mut self) -> Result<(), GapNftError> {
        if self.depth >= MAX_TREE_DEPTH {
            return Err(GapNftError::TreeFull);
        }
        let old_depth = self.depth;
        let old_root = self.root();
        let empty = self.zero_hashes[old_depth];
        let next_empty = hash_merkle_node(&empty, &empty);
        let new_root = hash_merkle_node(&old_root, &empty);
        self.zero_hashes.push(next_empty);
        self.depth = old_depth + 1;
        self.nodes.insert((self.depth, 0), new_root);
        Ok(())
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
        self.by_lo.contains_key(&LeDigest50(*nf))
    }

    /// Locate the unique pre-state live gap leaf `(lo, hi)` strictly containing `nf` (`lo < nf < hi`).
    pub fn find_containing_gap(&self, nf: &Digest50) -> Option<(u64, GapLeaf)> {
        if cmp_digest50(nf, &KEY_MIN) != Ordering::Greater || cmp_digest50(nf, &KEY_MAX) != Ordering::Less {
            return None;
        }
        let (_, &slot) = self.by_lo.range(..=LeDigest50(*nf)).next_back()?;
        let g = self.leaves[slot as usize];
        (cmp_digest50(&g.lo, nf) == Ordering::Less && cmp_digest50(nf, &g.hi) == Ordering::Less)
            .then_some((slot, g))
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
                self.by_lo.insert(LeDigest50(new_leaf.lo), tail_idx);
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
// Lean-emitted circuits (`PanZk.Zkvm.SortedGapNftSlabEmit`)
// ------------------------------------------------------------------------------------------------

/// `gapFrameCircuit`: the two `NFT_STATE_V1` messages and canonical roots and digests.
const GAP_FRAME_SLBC: &[u8] = include_bytes!("../artifacts/sorted_gap_nft/gap_frame.slbc");
/// `gapBridgeCircuit 0x1A`: one leaf-hash bridge row.
const GAP_BRIDGE_LEAF_SLBC: &[u8] = include_bytes!("../artifacts/sorted_gap_nft/gap_bridge_leaf.slbc");
/// `gapBridgeCircuit 0x1B`: one node-hash bridge row.
const GAP_BRIDGE_NODE_SLBC: &[u8] = include_bytes!("../artifacts/sorted_gap_nft/gap_bridge_node.slbc");
/// `gapLaneCircuit d` for `d = 1 ..= MAX_TREE_DEPTH`: one slot update of a depth-`d` tree.
const GAP_LANE_SLBC: [&[u8]; MAX_TREE_DEPTH] = [
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d1.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d2.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d3.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d4.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d5.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d6.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d7.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d8.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d9.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d10.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d11.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d12.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d13.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d14.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d15.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d16.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d17.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d18.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d19.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d20.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d21.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d22.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d23.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d24.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d25.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d26.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d27.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d28.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d29.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d30.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d31.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d32.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d33.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d34.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d35.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d36.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d37.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d38.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d39.slbc"),
    include_bytes!("../artifacts/sorted_gap_nft/gap_lane_d40.slbc"),
];

/// Word layout of `gapLaneCircuit d` (`PanZk.Zkvm.SortedGapNftSlabEmit`, section 6).
mod lane {
    pub const EN: usize = 0;
    pub const DOM_LEAF: usize = 1;
    pub const DOM_NODE: usize = 2;
    pub const TAIL_IN: usize = 3;
    pub const TAIL_OUT: usize = 4;
    pub const PRE_NEXT: usize = 5;
    pub const OLD_LO: usize = 6;
    pub const OLD_HI: usize = 13;
    pub const NEW_LO: usize = 20;
    pub const NEW_HI: usize = 27;
    pub const BOUND: usize = 34;
    pub const P_OLD_LEAF: usize = 41;
    pub const P_NEW_LEAF: usize = 48;
    /// `idx`, word `T` of level 0.
    pub const IDX: usize = 55;
    pub const STRIDE: usize = 51;
    /// Words of level `r` (`levelRows`); level `depth` holds only `T`, `CUR_OLD` and `CUR_NEW`.
    pub const T: usize = 0;
    pub const CUR_OLD: usize = 1;
    pub const CUR_NEW: usize = 8;
    pub const SIB: usize = 15;
    pub const MASK: usize = 22;
    pub const L_OLD: usize = 23;
    pub const L_NEW: usize = 30;
    pub const P_OLD: usize = 37;
    pub const P_NEW: usize = 44;
    /// Words of the comparison rows (`cmpRows`) after `aux(depth)`: the update-kind selectors and
    /// temporaries, then `newLo < newHi` (7 selectors, 7 carries), then `bound <= oldLo`
    /// (8 selectors, 7 carries).
    pub const SEL_HEAD: usize = 0;
    pub const SEL_APPEND: usize = 1;
    pub const HEAD_LT_CARRY: usize = 2;
    pub const APPEND_ADD_CARRY: usize = 3;
    pub const LT_SEL: usize = 4;
    pub const LT_CARRY: usize = 11;
    pub const LE_SEL: usize = 18;
    pub const LE_CARRY: usize = 26;
    pub const CMP_WORDS: usize = 33;

    pub const fn lvl(r: usize, j: usize) -> usize {
        IDX + r * STRIDE + j
    }
    pub const fn aux(depth: usize) -> usize {
        lvl(depth, 15)
    }
    pub const fn words(depth: usize) -> usize {
        aux(depth) + CMP_WORDS
    }
    /// `packedCodes left packed`: the 13 words of a 100-byte hash preimage.
    pub fn packed(left: usize, packed: usize) -> [usize; 13] {
        core::array::from_fn(|j| if j < 6 { left + j } else { packed + j - 6 })
    }
}

/// Word layout of `gapFrameCircuit`.
mod frame {
    pub const PRE_ROOT: usize = 0;
    pub const PRE_NEXT: usize = 7;
    pub const POST_ROOT: usize = 8;
    pub const POST_NEXT: usize = 15;
    pub const PRE_MSG: usize = 16;
    pub const POST_MSG: usize = 25;
    pub const PRE_DIGEST: usize = 34;
    pub const POST_DIGEST: usize = 41;
    pub const WORDS: usize = 48;
}

/// Words of a hash bridge row `[en, dom, packed(13), out(7)]`.
const BRIDGE_WORDS: usize = 22;

/// A pinned descriptor as the flat word system a word coprocessor runs.
fn load_word_system(bytes: &[u8], words: usize, what: &str) -> Result<WordSystem, GapNftError> {
    let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes)
        .map_err(|e| GapNftError::Layout(format!("{what} descriptor: {e:?}")))?;
    let sys = circuit
        .pure_and_system()
        .ok_or_else(|| GapNftError::Layout(format!("{what} descriptor is not AND rows only")))?;
    if sys.word_count != words {
        return Err(GapNftError::Layout(format!("{what} descriptor has {} words, expected {words}", sys.word_count)));
    }
    Ok(sys)
}

/// The carry word of `a + b + cin` that the comparison rows' carry gadget (`carryRow`) holds.
fn carries(a: u64, b: u64, cin: u64) -> u64 {
    let sum = a.wrapping_add(b).wrapping_add(cin);
    let carry_in = sum ^ a ^ b;
    (a & b) | (carry_in & (a ^ b))
}

/// Selector of a 400-bit comparison kind: the most significant limb where `x` and `y` differ,
/// or `None` when they are equal.
fn top_diff_limb(x: &[u64; 7], y: &[u64; 7]) -> Option<usize> {
    (0..7).rev().find(|&k| x[k] != y[k])
}

fn put_digest(w: &mut [u64], at: usize, d: &Digest50) {
    w[at..at + 7].copy_from_slice(&digest50_to_words(d));
}

/// One lane's values: the update, its sibling path and the digests along both paths
/// (`old_path[0]` the leaf hash, `old_path[depth]` the root).
struct LaneValues<'a> {
    en: bool,
    head: bool,
    idx: u64,
    tail_in: u64,
    tail_out: u64,
    pre_next: u64,
    old: GapLeaf,
    new: GapLeaf,
    bound: Digest50,
    sibs: &'a [Digest50],
    old_path: &'a [Digest50],
    new_path: &'a [Digest50],
}

/// The witness of `gapLaneCircuit depth` for `v`.
fn lane_witness(depth: usize, v: &LaneValues<'_>) -> Vec<u64> {
    use lane::*;
    let mut w = vec![0u64; words(depth)];
    w[EN] = u64::from(v.en);
    w[DOM_LEAF] = DOMAIN_LEAF as u64;
    w[DOM_NODE] = DOMAIN_NODE as u64;
    w[TAIL_IN] = v.tail_in;
    w[TAIL_OUT] = v.tail_out;
    w[PRE_NEXT] = v.pre_next;
    put_digest(&mut w, OLD_LO, &v.old.lo);
    put_digest(&mut w, OLD_HI, &v.old.hi);
    put_digest(&mut w, NEW_LO, &v.new.lo);
    put_digest(&mut w, NEW_HI, &v.new.hi);
    put_digest(&mut w, BOUND, &v.bound);
    let p_old = pack_two_digests_words(&v.old.lo, &v.old.hi);
    let p_new = pack_two_digests_words(&v.new.lo, &v.new.hi);
    w[P_OLD_LEAF..P_OLD_LEAF + 7].copy_from_slice(&p_old[6..]);
    w[P_NEW_LEAF..P_NEW_LEAF + 7].copy_from_slice(&p_new[6..]);
    for r in 0..=depth {
        w[lvl(r, T)] = v.idx >> r;
        put_digest(&mut w, lvl(r, CUR_OLD), &v.old_path[r]);
        put_digest(&mut w, lvl(r, CUR_NEW), &v.new_path[r]);
    }
    for r in 0..depth {
        let sib = &v.sibs[r];
        let right = (v.idx >> r) & 1 == 1;
        w[lvl(r, MASK)] = if right { !0 } else { 0 };
        put_digest(&mut w, lvl(r, SIB), sib);
        for (cur, l_at, p_at) in [(&v.old_path[r], L_OLD, P_OLD), (&v.new_path[r], L_NEW, P_NEW)] {
            let (l, rt) = if right { (sib, cur) } else { (cur, sib) };
            put_digest(&mut w, lvl(r, l_at), l);
            w[lvl(r, p_at)..lvl(r, p_at) + 7].copy_from_slice(&pack_two_digests_words(l, rt)[6..]);
        }
    }
    let a = aux(depth);
    w[a + SEL_HEAD] = if v.head { !0 } else { 0 };
    w[a + SEL_APPEND] = !w[a + SEL_HEAD];
    w[a + HEAD_LT_CARRY] = carries(v.idx, !v.pre_next, 1);
    w[a + APPEND_ADD_CARRY] = carries(v.tail_in, 1, 0);
    let (new_lo, new_hi) = (digest50_to_words(&v.new.lo), digest50_to_words(&v.new.hi));
    let (bound, old_lo) = (digest50_to_words(&v.bound), digest50_to_words(&v.old.lo));
    for k in 0..7 {
        w[a + LT_CARRY + k] = carries(new_lo[k], !new_hi[k], 1);
        w[a + LE_CARRY + k] = carries(bound[k], !old_lo[k], 1);
    }
    w[a + LT_SEL + top_diff_limb(&new_lo, &new_hi).unwrap_or(0)] = !0;
    w[a + LE_SEL + top_diff_limb(&bound, &old_lo).unwrap_or(7)] = !0;
    w
}

/// The witness of `gapFrameCircuit`.
fn frame_witness(witness: &BatchInsertWitness) -> Vec<u64> {
    let stmt = &witness.statement;
    let mut w = vec![0u64; frame::WORDS];
    put_digest(&mut w, frame::PRE_ROOT, &witness.pre_root);
    w[frame::PRE_NEXT] = witness.pre_next_free_idx;
    put_digest(&mut w, frame::POST_ROOT, &witness.post_root);
    w[frame::POST_NEXT] = witness.post_next_free_idx;
    w[frame::PRE_MSG..frame::PRE_MSG + 9]
        .copy_from_slice(&pack_nft_state_msg_words(&witness.pre_root, witness.pre_next_free_idx));
    w[frame::POST_MSG..frame::POST_MSG + 9]
        .copy_from_slice(&pack_nft_state_msg_words(&witness.post_root, witness.post_next_free_idx));
    put_digest(&mut w, frame::PRE_DIGEST, &stmt.pre_state_digest);
    put_digest(&mut w, frame::POST_DIGEST, &stmt.post_state_digest);
    w
}

/// Coprocessor proofs for the Sorted-Gap Nullifier Tree embedded inside a `dsig-slab` table
/// (used both standalone via [`BatchInsertProof`] and composed directly inside `dsig-sheetpan`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GapNftCoProofs {
    pub frame: WordAndProof,
    pub lanes: SimdWordAndProof,
    pub leaf_keccak: SpongeProof,
    pub leaf_bridge: SimdWordAndProof,
    pub node_keccak: SpongeProof,
    pub node_bridge: SimdWordAndProof,
    pub state_keccak: SpongeProof,
    pub hash_chan: ChannelProof,
}

impl GapNftCoProofs {
    /// The eight coprocessor proofs, each `u32 LE length || bytes`, in field order.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for part in [
            self.frame.to_bytes(),
            self.lanes.to_bytes(),
            self.leaf_keccak.to_bytes(),
            self.leaf_bridge.to_bytes(),
            self.node_keccak.to_bytes(),
            self.node_bridge.to_bytes(),
            self.state_keccak.to_bytes(),
            self.hash_chan.to_bytes(),
        ] {
            out.extend_from_slice(&(part.len() as u32).to_le_bytes());
            out.extend_from_slice(&part);
        }
        out
    }

    /// Decode [`Self::to_bytes`] from the front of `bytes`, returning the proofs and the rest.
    pub fn take_from_bytes(bytes: &[u8]) -> Option<(Self, &[u8])> {
        let mut rest = bytes;
        let r = &mut rest;
        let frame = WordAndProof::from_bytes(take_blob(r)?)?;
        let lanes = SimdWordAndProof::from_bytes(take_blob(r)?)?;
        let leaf_keccak = SpongeProof::from_bytes(take_blob(r)?)?;
        let leaf_bridge = SimdWordAndProof::from_bytes(take_blob(r)?)?;
        let node_keccak = SpongeProof::from_bytes(take_blob(r)?)?;
        let node_bridge = SimdWordAndProof::from_bytes(take_blob(r)?)?;
        let state_keccak = SpongeProof::from_bytes(take_blob(r)?)?;
        let hash_chan = ChannelProof::from_bytes(take_blob(r)?)?;
        Some((
            Self { frame, lanes, leaf_keccak, leaf_bridge, node_keccak, node_bridge, state_keccak, hash_chan },
            rest,
        ))
    }
}

/// The first `n` bytes of `*rest`, advancing it past them.
pub(crate) fn take_front<'a>(rest: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, tail) = rest.split_at_checked(n)?;
    *rest = tail;
    Some(head)
}

/// One `u32 LE length || bytes` blob from the front of `*rest`.
pub(crate) fn take_blob<'a>(rest: &mut &'a [u8]) -> Option<&'a [u8]> {
    let len = u32::from_le_bytes(take_front(rest, 4)?.try_into().ok()?) as usize;
    take_front(rest, len)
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

fn prove_err<E: core::fmt::Debug>(what: &'static str) -> impl FnOnce(E) -> GapNftError {
    move |e| GapNftError::Prove(format!("{what}: {e:?}"))
}

fn verify_err<E: core::fmt::Debug>(what: &'static str) -> impl FnOnce(E) -> GapNftError {
    move |e| GapNftError::Verify(format!("{what}: {e:?}"))
}

fn layout_err(what: &str) -> impl Fn(dsig_slab::word_ops::WordOpsError) -> GapNftError + '_ {
    move |e| GapNftError::Layout(format!("{what}: {e:?}"))
}

/// Composable `dsig-slab` circuit plan for run-grouped Sorted-Gap Nullifier Tree transitions
/// (`pre_state_digest -> post_state_digest`).
///
/// Every slot update is one lane of the `lane` segment running `gapLaneCircuit depth`: run `r`
/// is a head lane (its gap split in place) followed by `m_r` append lanes. The lanes'
/// update kinds come from the public `run_lengths`; `add_wiring` pins them and links the lanes:
/// roots and tail chain from lane to lane, each append starts where the previous leaf of its run
/// ended, the last append ends at its run's `hi`, each head's `bound` is the previous run's `hi`,
/// and the appends' `newLo` are the public nullifiers. Each lane emits its leaf and node hash
/// tuples on `hash_chan`, received by the `TurboShake12` bridges.
pub struct GapNftPlan {
    depth: usize,
    run_lengths: Vec<usize>,
    frame_sys: WordSystem,
    lane_sys: WordSystem,
    leaf_bridge_sys: WordSystem,
    node_bridge_sys: WordSystem,
    /// `true` for a head lane, `false` for an append lane, one entry per update.
    heads: Vec<bool>,
    /// The append lane whose `newLo` is block nullifier `i`.
    nf_lanes: Vec<usize>,
    lane_vars: usize,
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
        let mut heads = Vec::with_capacity(run_lengths.len() + total_nfs);
        let mut nf_lanes = Vec::with_capacity(total_nfs);
        for &m in run_lengths {
            heads.push(true);
            for _ in 0..m {
                nf_lanes.push(heads.len());
                heads.push(false);
            }
        }
        let num_updates = heads.len();
        Ok(Self {
            depth,
            run_lengths: run_lengths.to_vec(),
            frame_sys: load_word_system(GAP_FRAME_SLBC, frame::WORDS, "frame")?,
            lane_sys: load_word_system(GAP_LANE_SLBC[depth - 1], lane::words(depth), "lane")?,
            leaf_bridge_sys: load_word_system(GAP_BRIDGE_LEAF_SLBC, BRIDGE_WORDS, "leaf bridge")?,
            node_bridge_sys: load_word_system(GAP_BRIDGE_NODE_SLBC, BRIDGE_WORDS, "node bridge")?,
            heads,
            nf_lanes,
            lane_vars: num_updates.next_power_of_two().trailing_zeros() as usize,
            leaf_log_inst: (2 * num_updates).next_power_of_two().trailing_zeros() as usize,
            node_log_inst: (2 * num_updates * depth).next_power_of_two().trailing_zeros() as usize,
        })
    }

    /// Segment `(name, bit_vars)` entries required by this plan in a host `dsig-slab` [`Layout`].
    pub fn segment_specs(&self, prefix: &str) -> Vec<(String, usize)> {
        vec![
            (seg_name(prefix, "frame"), WordAndCo::segment_vars(&self.frame_sys)),
            (seg_name(prefix, "lane"), SimdWordAndCo::segment_vars(&self.lane_sys, self.lane_vars)),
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

    fn frame_co<'a>(&'a self, layout: &Layout, prefix: &str) -> Result<WordAndCo<'a>, GapNftError> {
        WordAndCo::new(layout, &seg_name(prefix, "frame"), &self.frame_sys).map_err(layout_err("frame co"))
    }

    fn lane_co<'a>(&'a self, layout: &Layout, prefix: &str) -> Result<SimdWordAndCo<'a>, GapNftError> {
        SimdWordAndCo::new(layout, &seg_name(prefix, "lane"), &self.lane_sys, self.lane_vars)
            .map_err(layout_err("lane co"))
    }

    fn bridge_co<'a>(&'a self, layout: &Layout, prefix: &str, leaf: bool) -> Result<SimdWordAndCo<'a>, GapNftError> {
        let (base, sys, log_inst) = if leaf {
            ("leaf_b", &self.leaf_bridge_sys, self.leaf_log_inst)
        } else {
            ("node_b", &self.node_bridge_sys, self.node_log_inst)
        };
        SimdWordAndCo::new(layout, &seg_name(prefix, base), sys, log_inst).map_err(layout_err(base))
    }

    fn sponge_co(&self, layout: &Layout, prefix: &str, base: &str) -> Result<KeccakSponge1BlockCo, GapNftError> {
        let name = seg_name(prefix, base);
        let seg = layout.id(&name).ok_or_else(|| GapNftError::Layout(format!("missing segment {name}")))?;
        let (instances, bytes, domain) = match base {
            "leaf_k" => (1usize << self.leaf_log_inst, 100, DOMAIN_LEAF),
            "node_k" => (1usize << self.node_log_inst, 100, DOMAIN_NODE),
            _ => (2, NFT_STATE_MSG_BYTES, DOMAIN_NFT_STATE),
        };
        KeccakSponge1BlockCo::new(KeccakVariant::TurboShake12, seg, instances, bytes, domain)
            .map_err(|e| GapNftError::Layout(format!("{base}: {e:?}")))
    }

    /// Bit position of word `word_idx` (`0..7`) of block nullifier `nf_idx` inside the committed
    /// `lane` segment, allowing host circuits (such as `dsig-sheetpan`) to wire block transactions
    /// directly onto the proved Sorted-Gap Nullifier Tree nullifiers.
    pub fn batch_nullifier_bit_position(
        &self,
        layout: &Layout,
        prefix: &str,
        nf_idx: usize,
        word_idx: usize,
    ) -> Result<usize, GapNftError> {
        if nf_idx >= self.nf_lanes.len() || word_idx >= 7 {
            return Err(GapNftError::Layout("nullifier or word index out of bounds".into()));
        }
        let lane_co = self.lane_co(layout, prefix)?;
        Ok(lane_co.bit_position(layout, self.nf_lanes[nf_idx], lane::NEW_LO + word_idx, 0))
    }

    /// Every hash tuple a lane emits, `[dom, packed(13), out(7)]` (`leafTupleOld`,
    /// `leafTupleNew`, `nodeTupleOld r`, `nodeTupleNew r` with their domain and output words).
    fn lane_hash_tuples(&self) -> Vec<Vec<usize>> {
        use lane::*;
        let tuple = |dom: usize, packed: [usize; 13], out: usize| -> Vec<usize> {
            let mut t = Vec::with_capacity(21);
            t.push(dom);
            t.extend_from_slice(&packed);
            t.extend(out..out + 7);
            t
        };
        let mut out = vec![
            tuple(DOM_LEAF, packed(OLD_LO, P_OLD_LEAF), lvl(0, CUR_OLD)),
            tuple(DOM_LEAF, packed(NEW_LO, P_NEW_LEAF), lvl(0, CUR_NEW)),
        ];
        for r in 0..self.depth {
            out.push(tuple(DOM_NODE, packed(lvl(r, L_OLD), lvl(r, P_OLD)), lvl(r + 1, CUR_OLD)));
            out.push(tuple(DOM_NODE, packed(lvl(r, L_NEW), lvl(r, P_NEW)), lvl(r + 1, CUR_NEW)));
        }
        out
    }

    fn hash_channel(&self, layout: &Layout, prefix: &str) -> Result<ChannelCo, GapNftError> {
        let map_e = |e| GapNftError::Layout(format!("hash channel: {e:?}"));
        let seg_id = |base: &str| -> Result<SegId, GapNftError> {
            let n = seg_name(prefix, base);
            layout.id(&n).ok_or_else(|| GapNftError::Layout(format!("missing segment {n}")))
        };
        let lane_seg = seg_id("lane")?;
        let lane_wv = self.lane_sys.transparent_word_vars();
        let emit = self
            .lane_hash_tuples()
            .iter()
            .map(|t| ChannelPort::from_word_layout(lane_seg, 1usize << self.lane_vars, lane_wv, lane::EN, 0, t))
            .collect::<Result<Vec<_>, _>>()
            .map_err(map_e)?;
        let bridge_wv = self.leaf_bridge_sys.transparent_word_vars();
        let bt: [usize; 21] = core::array::from_fn(|k| 1 + k);
        let recv = vec![
            ChannelPort::from_word_layout(seg_id("leaf_b")?, 1usize << self.leaf_log_inst, bridge_wv, 0, 0, &bt)
                .map_err(map_e)?,
            ChannelPort::from_word_layout(seg_id("node_b")?, 1usize << self.node_log_inst, bridge_wv, 0, 0, &bt)
                .map_err(map_e)?,
        ];
        ChannelCo::new(emit, recv).map_err(map_e)
    }

    /// Append all Sorted-Gap Nullifier Tree public-statement pins, lane links, `NftStateDigest`
    /// sponge bindings, and Merkle leaf/node Keccak bridge bindings onto `w`.
    pub fn add_wiring(
        &self,
        layout: &Layout,
        prefix: &str,
        stmt: &BatchInsertStatement,
        w: &mut Wiring,
    ) -> Result<(), GapNftError> {
        use lane::*;
        let frame_co = self.frame_co(layout, prefix)?;
        let lane_co = self.lane_co(layout, prefix)?;
        let fp = |word: usize| frame_co.bit_position(layout, word, 0);
        let lp = |u: usize, word: usize| lane_co.bit_position(layout, u, word, 0);
        let link = |w: &mut Wiring, p: usize, q: usize, words: usize| {
            for k in 0..words {
                w.equal_run(p + 64 * k, q + 64 * k, 64);
            }
        };
        let pin = |w: &mut Wiring, p: usize, d: &Digest50| {
            for (k, v) in digest50_to_words(d).into_iter().enumerate() {
                w.fix_word(p + 64 * k, v, 64);
            }
        };
        // The public statement: both state digests and the block nullifiers.
        pin(w, fp(frame::PRE_DIGEST), &stmt.pre_state_digest);
        pin(w, fp(frame::POST_DIGEST), &stmt.post_state_digest);
        if stmt.nullifiers.len() != self.nf_lanes.len() {
            return Err(GapNftError::InvalidWitness("nullifier count does not match run_lengths".into()));
        }
        for (nf, &u) in stmt.nullifiers.iter().zip(&self.nf_lanes) {
            pin(w, lp(u, NEW_LO), nf);
        }

        // Lanes: enabled iff they carry an update, with their public update kind.
        let n = self.heads.len();
        let d = self.depth;
        for u in 0..(1usize << self.lane_vars) {
            w.fix_word(lp(u, EN), u64::from(u < n), 64);
        }
        for (u, &head) in self.heads.iter().enumerate() {
            w.fix_word(lp(u, aux(d) + SEL_HEAD), if head { !0 } else { 0 }, 64);
            w.fix_word(lp(u, aux(d) + SEL_APPEND), if head { 0 } else { !0 }, 64);
            link(w, lp(u, PRE_NEXT), fp(frame::PRE_NEXT), 1);
        }
        // Roots and tail chain from the pre-state through every lane to the post-state.
        link(w, lp(0, lvl(d, CUR_OLD)), fp(frame::PRE_ROOT), 7);
        link(w, lp(0, TAIL_IN), fp(frame::PRE_NEXT), 1);
        for u in 0..n - 1 {
            link(w, lp(u, lvl(d, CUR_NEW)), lp(u + 1, lvl(d, CUR_OLD)), 7);
            link(w, lp(u, TAIL_OUT), lp(u + 1, TAIL_IN), 1);
        }
        link(w, lp(n - 1, lvl(d, CUR_NEW)), fp(frame::POST_ROOT), 7);
        link(w, lp(n - 1, TAIL_OUT), fp(frame::POST_NEXT), 1);
        // Runs: `(lo, hi) -> (lo, nf_0)`, then `(nf_0, nf_1), ..., (nf_{m-1}, hi)`; each run's gap
        // starts at or after the previous run's `hi`.
        let mut head = 0usize;
        let mut prev_head: Option<usize> = None;
        for &m in &self.run_lengths {
            for u in head..head + m {
                link(w, lp(u, NEW_HI), lp(u + 1, NEW_LO), 7);
            }
            link(w, lp(head + m, NEW_HI), lp(head, OLD_HI), 7);
            match prev_head {
                Some(p) => link(w, lp(head, BOUND), lp(p, OLD_HI), 7),
                None => pin(w, lp(head, BOUND), &KEY_MIN),
            }
            prev_head = Some(head);
            head += m + 1;
        }

        // The frame's packed state messages and digests are the `state_k` sponge's input and output.
        let state_keccak = self.sponge_co(layout, prefix, "state_k")?;
        for (inst, msg, dig) in [(0usize, frame::PRE_MSG, frame::PRE_DIGEST), (1, frame::POST_MSG, frame::POST_DIGEST)] {
            for j in 0..8 {
                w.equal_run(fp(msg + j), state_keccak.bit_position(layout, inst, j * 64, false), 64);
            }
            w.equal_run(fp(msg + 8), state_keccak.bit_position(layout, inst, 8 * 64, false), 48);
            w.fix_word(fp(msg + 8) + 48, 0, 16);
            for j in 0..6 {
                w.equal_run(fp(dig + j), state_keccak.bit_position(layout, inst, j * 64, true), 64);
            }
            w.equal_run(fp(dig + 6), state_keccak.bit_position(layout, inst, 6 * 64, true), 16);
            w.fix_word(fp(dig + 6) + 16, 0, 48);
        }

        // Each bridge row is the input and output of one `TurboShake12` sponge instance.
        for (leaf, k_base) in [(true, "leaf_k"), (false, "node_k")] {
            let keccak = self.sponge_co(layout, prefix, k_base)?;
            let bridge = self.bridge_co(layout, prefix, leaf)?;
            let instances = 1usize << if leaf { self.leaf_log_inst } else { self.node_log_inst };
            for i in 0..instances {
                // Input: 12 full u64 words + low 32 bits of word 12 = 100 bytes; high 32 bits = 0.
                for j in 0..12 {
                    w.equal_run(
                        bridge.bit_position(layout, i, 2 + j, 0),
                        keccak.bit_position(layout, i, j * 64, false),
                        64,
                    );
                }
                w.equal_run(bridge.bit_position(layout, i, 14, 0), keccak.bit_position(layout, i, 12 * 64, false), 32);
                w.fix_word(bridge.bit_position(layout, i, 14, 32), 0, 32);
                // Output: 6 full u64 words + low 16 bits of word 6 = 50 bytes; high 48 bits = 0.
                for j in 0..6 {
                    w.equal_run(
                        bridge.bit_position(layout, i, 15 + j, 0),
                        keccak.bit_position(layout, i, j * 64, true),
                        64,
                    );
                }
                w.equal_run(bridge.bit_position(layout, i, 21, 0), keccak.bit_position(layout, i, 6 * 64, true), 16);
                w.fix_word(bridge.bit_position(layout, i, 21, 16), 0, 48);
            }
        }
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
        let depth = self.depth;
        if stmt.depth != depth {
            return Err(GapNftError::InvalidDepth);
        }
        if witness.runs.len() != self.run_lengths.len()
            || witness.runs.iter().zip(&self.run_lengths).any(|(r, &m)| r.nullifiers.len() != m)
        {
            return Err(GapNftError::InvalidWitness("run shape mismatch".into()));
        }
        if witness.updates.len() != self.heads.len() {
            return Err(GapNftError::InvalidWitness("update count mismatch".into()));
        }
        if witness.updates.iter().any(|u| u.siblings.len() != depth) {
            return Err(GapNftError::InvalidWitness("sibling path length != depth".into()));
        }
        if enforce_honest_check {
            if nft_state_digest(&witness.pre_root, witness.pre_next_free_idx) != stmt.pre_state_digest {
                return Err(GapNftError::InvalidWitness(
                    "pre_state_digest does not match (pre_root, pre_next_free_idx)".into(),
                ));
            }
            if nft_state_digest(&witness.post_root, witness.post_next_free_idx) != stmt.post_state_digest {
                return Err(GapNftError::InvalidWitness(
                    "post_state_digest does not match (post_root, post_next_free_idx)".into(),
                ));
            }
        }

        // 1. The frame.
        let frame_w = frame_witness(witness);
        if enforce_honest_check && !self.frame_sys.eval_check(&frame_w) {
            return Err(GapNftError::InvalidWitness("frame constraints not satisfied".into()));
        }
        self.frame_co(layout, prefix)?.fill(layout, &frame_w, table_words);

        // 2. One lane per update, then disabled padding lanes; collect every hash invocation.
        let num_lanes = 1usize << self.lane_vars;
        let mut lanes: Vec<Vec<u64>> = Vec::with_capacity(num_lanes);
        let mut leaf_ios: Vec<(Digest50, Digest50, Digest50)> = Vec::with_capacity(2 * self.heads.len());
        let mut node_ios: Vec<(Digest50, Digest50, Digest50)> = Vec::with_capacity(2 * self.heads.len() * depth);
        let mut tail = witness.pre_next_free_idx;
        let mut bound = KEY_MIN;
        for (upd, &head) in witness.updates.iter().zip(&self.heads) {
            let mut paths: [Vec<Digest50>; 2] = [Vec::with_capacity(depth + 1), Vec::with_capacity(depth + 1)];
            for (path, leaf) in paths.iter_mut().zip([&upd.old_leaf, &upd.new_leaf]) {
                let lh = leaf.hash();
                leaf_ios.push((leaf.lo, leaf.hi, lh));
                path.push(lh);
                for (r, sib) in upd.siblings.iter().enumerate() {
                    let cur = path[r];
                    let (l, rt) = if (upd.idx >> r) & 1 == 1 { (*sib, cur) } else { (cur, *sib) };
                    let parent = hash_merkle_node(&l, &rt);
                    node_ios.push((l, rt, parent));
                    path.push(parent);
                }
            }
            if enforce_honest_check {
                let u = lanes.len();
                let chained_from = if u == 0 { witness.pre_root } else { witness.updates[u - 1].new_root };
                if paths[0][depth] != upd.old_root || paths[1][depth] != upd.new_root {
                    return Err(GapNftError::InvalidWitness(format!(
                        "update {u}: Merkle path does not authenticate its roots"
                    )));
                }
                if upd.old_root != chained_from {
                    return Err(GapNftError::InvalidWitness(format!("update {u}: roots do not chain")));
                }
            }
            let tail_out = if head { tail } else { tail.wrapping_add(1) };
            let lw = lane_witness(
                depth,
                &LaneValues {
                    en: true,
                    head,
                    idx: upd.idx,
                    tail_in: tail,
                    tail_out,
                    pre_next: witness.pre_next_free_idx,
                    old: upd.old_leaf,
                    new: upd.new_leaf,
                    bound: if head { bound } else { KEY_MIN },
                    sibs: &upd.siblings,
                    old_path: &paths[0],
                    new_path: &paths[1],
                },
            );
            if enforce_honest_check && !self.lane_sys.eval_check(&lw) {
                return Err(GapNftError::InvalidWitness(format!(
                    "lane {} constraints not satisfied",
                    lanes.len()
                )));
            }
            lanes.push(lw);
            if head {
                bound = upd.old_leaf.hi;
            }
            tail = tail_out;
        }
        if enforce_honest_check
            && (witness.updates.last().map(|u| u.new_root) != Some(witness.post_root)
                || tail != witness.post_next_free_idx)
        {
            return Err(GapNftError::InvalidWitness("updates do not end at the post-state".into()));
        }
        let zeros = vec![KEY_MIN; depth + 1];
        let pad = lane_witness(
            depth,
            &LaneValues {
                en: false,
                head: false,
                idx: 0,
                tail_in: 0,
                tail_out: 1,
                pre_next: 0,
                old: GapLeaf::EMPTY,
                new: GapLeaf { lo: KEY_MIN, hi: digest50_from_u64(1) },
                bound: KEY_MIN,
                sibs: &zeros[..depth],
                old_path: &zeros,
                new_path: &zeros,
            },
        );
        lanes.resize(num_lanes, pad);
        self.lane_co(layout, prefix)?.fill(layout, &lanes, table_words);

        // 3. Fill `leaf_k` + `leaf_b`, `node_k` + `node_b`, and `state_k`.
        for (leaf, k_base, ios) in [(true, "leaf_k", &leaf_ios), (false, "node_k", &node_ios)] {
            let keccak = self.sponge_co(layout, prefix, k_base)?;
            let bridge = self.bridge_co(layout, prefix, leaf)?;
            let (instances, domain) = if leaf {
                (1usize << self.leaf_log_inst, DOMAIN_LEAF)
            } else {
                (1usize << self.node_log_inst, DOMAIN_NODE)
            };
            let zero_out = if leaf { GapLeaf::EMPTY.hash() } else { hash_merkle_node(&KEY_MIN, &KEY_MIN) };
            let mut msgs: Vec<Vec<u8>> = Vec::with_capacity(instances);
            let mut rows: Vec<Vec<u64>> = Vec::with_capacity(instances);
            for i in 0..instances {
                let (en, a, b, out) = match ios.get(i) {
                    Some(&(a, b, out)) => (1u64, a, b, out),
                    None => (0u64, KEY_MIN, KEY_MIN, zero_out),
                };
                msgs.push([a.as_slice(), b.as_slice()].concat());
                let mut row = vec![0u64; BRIDGE_WORDS];
                row[0] = en;
                row[1] = domain as u64;
                row[2..15].copy_from_slice(&pack_two_digests_words(&a, &b));
                row[15..22].copy_from_slice(&digest50_to_words(&out));
                rows.push(row);
            }
            keccak.fill(layout, &msgs, table_words);
            bridge.fill(layout, &rows, table_words);
        }
        let pre_msg = encode_nft_state_msg(&witness.pre_root, witness.pre_next_free_idx).to_vec();
        let post_msg = encode_nft_state_msg(&witness.post_root, witness.post_next_free_idx).to_vec();
        self.sponge_co(layout, prefix, "state_k")?.fill(layout, &[pre_msg, post_msg], table_words);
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
        let frame_co = self.frame_co(layout, prefix)?;
        let lane_co = self.lane_co(layout, prefix)?;
        let leaf_k = self.sponge_co(layout, prefix, "leaf_k")?;
        let leaf_b = self.bridge_co(layout, prefix, true)?;
        let node_k = self.sponge_co(layout, prefix, "node_k")?;
        let node_b = self.bridge_co(layout, prefix, false)?;
        let state_k = self.sponge_co(layout, prefix, "state_k")?;
        let hash_chan = self.hash_channel(layout, prefix)?;
        Ok(GapNftCoProofs {
            frame: sp.run(&frame_co, rng, t).map_err(prove_err("frame"))?,
            lanes: sp.run(&lane_co, rng, t).map_err(prove_err("lane"))?,
            leaf_keccak: sp.run(&leaf_k, rng, t).map_err(prove_err("leaf_k"))?,
            leaf_bridge: sp.run(&leaf_b, rng, t).map_err(prove_err("leaf_b"))?,
            node_keccak: sp.run(&node_k, rng, t).map_err(prove_err("node_k"))?,
            node_bridge: sp.run(&node_b, rng, t).map_err(prove_err("node_b"))?,
            state_keccak: sp.run(&state_k, rng, t).map_err(prove_err("state_k"))?,
            hash_chan: sp.run(&hash_chan, rng, t).map_err(prove_err("hash_chan"))?,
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
        let frame_co = self.frame_co(layout, prefix)?;
        let lane_co = self.lane_co(layout, prefix)?;
        let leaf_k = self.sponge_co(layout, prefix, "leaf_k")?;
        let leaf_b = self.bridge_co(layout, prefix, true)?;
        let node_k = self.sponge_co(layout, prefix, "node_k")?;
        let node_b = self.bridge_co(layout, prefix, false)?;
        let state_k = self.sponge_co(layout, prefix, "state_k")?;
        let hash_chan = self.hash_channel(layout, prefix)?;
        sv.run(&frame_co, &proofs.frame, t).map_err(verify_err("frame"))?;
        sv.run(&lane_co, &proofs.lanes, t).map_err(verify_err("lane"))?;
        sv.run(&leaf_k, &proofs.leaf_keccak, t).map_err(verify_err("leaf_k"))?;
        sv.run(&leaf_b, &proofs.leaf_bridge, t).map_err(verify_err("leaf_b"))?;
        sv.run(&node_k, &proofs.node_keccak, t).map_err(verify_err("node_k"))?;
        sv.run(&node_b, &proofs.node_bridge, t).map_err(verify_err("node_b"))?;
        sv.run(&state_k, &proofs.state_keccak, t).map_err(verify_err("state_k"))?;
        sv.run(&hash_chan, &proofs.hash_chan, t).map_err(verify_err("hash_chan"))?;
        Ok(())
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
    let mut sp = SlabProver::commit(layout.clone(), table_words, target, dsig_binfield::Destination::Chain, &stmt_bytes, &mut t)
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
        dsig_binfield::Destination::Chain,
        &stmt_bytes,
        &mut t,
    )
    .map_err(|e| GapNftError::Verify(format!("slab verifier init: {e:?}")))?;

    plan.verify_coprocessors(&layout, "", &mut sv, &proof.co, &mut t)?;
    sv.run(&wiring, &proof.wiring, &mut t)
        .map_err(|e| GapNftError::Verify(format!("wiring: {e:?}")))?;
    sv.finish(&proof.opening, &mut t)
        .map_err(|e| GapNftError::Verify(format!("opening: {e:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_gaps_match_slot_order_scans() {
        let mut tree = SortedGapTree::new(11).unwrap();
        // Bit reversal makes adjacent insertions alternate halves of the key space.
        let key = |i: u64| {
            let mut d = digest50_from_u64(i);
            d[49] = (i as u8).reverse_bits();
            d
        };
        for i in (1..=1024).step_by(4) {
            let mut batch = [key(i), key(i + 1), key(i + 2), key(i + 3)];
            batch.sort_by(cmp_digest50);
            for x in batch.into_iter().chain([KEY_MIN, KEY_MAX, key(i - 1), key(i + 257)]) {
                let leaves = tree.live_leaves();
                let found = leaves.iter().enumerate().find(|(_, g)| {
                    cmp_digest50(&g.lo, &x).is_lt() && cmp_digest50(&x, &g.hi).is_lt()
                });
                assert_eq!(tree.find_containing_gap(&x), found.map(|(j, &g)| (j as u64, g)));
                assert_eq!(tree.contains_nullifier(&x), leaves[1..].iter().any(|g| g.lo == x));
            }
            let witness = tree.apply_batch(&batch).unwrap();
            for u in witness.updates {
                assert_eq!(merkle_root_from_path(u.old_leaf.hash(), u.idx, &u.siblings), u.old_root);
                assert_eq!(merkle_root_from_path(u.new_leaf.hash(), u.idx, &u.siblings), u.new_root);
            }
            for x in batch {
                assert!(tree.contains_nullifier(&x));
                assert!(tree.find_containing_gap(&x).is_none());
            }
        }
    }

    /// Every pinned descriptor is byte-identical to the Lean emission recorded in `SHA256SUMS`.
    #[test]
    fn pinned_descriptors_match_lean_sha256() {
        let sums = include_str!("../artifacts/sorted_gap_nft/SHA256SUMS");
        let mut files: Vec<(String, &[u8])> = vec![
            ("gap_frame.slbc".into(), GAP_FRAME_SLBC),
            ("gap_bridge_leaf.slbc".into(), GAP_BRIDGE_LEAF_SLBC),
            ("gap_bridge_node.slbc".into(), GAP_BRIDGE_NODE_SLBC),
        ];
        for d in 1..=MAX_TREE_DEPTH {
            files.push((format!("gap_lane_d{d}.slbc"), GAP_LANE_SLBC[d - 1]));
        }
        assert_eq!(sums.lines().count(), files.len());
        for (name, bytes) in &files {
            let line = sums
                .lines()
                .find(|l| l.split_whitespace().nth(1) == Some(name.as_str()))
                .unwrap_or_else(|| panic!("{name} missing from SHA256SUMS"));
            let hex: String = dsig_realcrypto::sha256::sha256(bytes).iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(&line[..64], hex, "{name}");
        }
    }

    /// Every lane descriptor loads as a flat AND system with the layout this module fills.
    #[test]
    fn every_depth_lane_descriptor_loads() {
        for d in 1..=MAX_TREE_DEPTH {
            let sys = load_word_system(GAP_LANE_SLBC[d - 1], lane::words(d), "lane").unwrap();
            assert!(sys.blocks.is_empty());
        }
    }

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

        let proof1 = prove_batch_nullifier_insert(&wit1, BinTarget::Everyday80, [0x11; 32]).unwrap();
        verify_batch_nullifier_insert(&wit1.statement, &proof1, BinTarget::Everyday80).unwrap();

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

        let proof4 = prove_batch_nullifier_insert(&wit4, BinTarget::Everyday80, [0x22; 32]).unwrap();
        verify_batch_nullifier_insert(&wit4.statement, &proof4, BinTarget::Everyday80).unwrap();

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
        let proof_mr = prove_batch_nullifier_insert(&wit_mr, BinTarget::Everyday80, [0x33; 32]).unwrap();
        verify_batch_nullifier_insert(&wit_mr.statement, &proof_mr, BinTarget::Everyday80).unwrap();

        // Wrong post_state_digest (or mismatched next_free_idx) rejected by verifier.
        let mut wrong_stmt = wit4.statement.clone();
        wrong_stmt.post_state_digest[0] ^= 1;
        assert!(verify_batch_nullifier_insert(&wrong_stmt, &proof4, BinTarget::Everyday80).is_err());

        let mut wrong_idx_stmt = wit4.statement.clone();
        wrong_idx_stmt.post_state_digest = nft_state_digest(&wit4.post_root, wit4.post_next_free_idx + 1);
        assert!(
            verify_batch_nullifier_insert(&wrong_idx_stmt, &proof4, BinTarget::Everyday80).is_err(),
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
                prove_batch_nullifier_insert(&forged_wit, BinTarget::Everyday80, [0x44; 32]).is_err(),
                "duplicate nullifier in-block MUST fail honest batch_logic strict < check"
            );
            let hp = prove_batch_nullifier_insert_inner(&forged_wit, BinTarget::Everyday80, [0x44; 32], false)
                .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_wit.statement, &hp, BinTarget::Everyday80).is_err(),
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
                prove_batch_nullifier_insert(&forged_wit, BinTarget::Everyday80, [0x45; 32]).is_err(),
                "already-spent boundary ({label}) MUST be rejected by honest strict < check"
            );
            let hp = prove_batch_nullifier_insert_inner(&forged_wit, BinTarget::Everyday80, [0x45; 32], false)
                .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_wit.statement, &hp, BinTarget::Everyday80).is_err(),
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
                prove_batch_nullifier_insert(&forged_wide, BinTarget::Everyday80, [0x46; 32]).is_err(),
                "wide-bracket non-adjacent gap forgery MUST be rejected by honest prover check"
            );
            let hostile_proof =
                prove_batch_nullifier_insert_inner(&forged_wide, BinTarget::Everyday80, [0x47; 32], false)
                    .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_wide.statement, &hostile_proof, BinTarget::Everyday80)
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
                prove_batch_nullifier_insert(&forged_cross_gap, BinTarget::Everyday80, [0x48; 32]).is_err(),
                "multi-run cross-gap boundary forgery (hi_0 > lo_1) MUST fail honest prover check"
            );
            let hp = prove_batch_nullifier_insert_inner(
                &forged_cross_gap,
                BinTarget::Everyday80,
                [0x48; 32],
                false,
            )
            .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_cross_gap.statement, &hp, BinTarget::Everyday80).is_err(),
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
                prove_batch_nullifier_insert(&forged_idx_wit, BinTarget::Everyday80, [0x49; 32]).is_err(),
                "forged pre_next_free_idx against honest pre_state_digest MUST fail honest check"
            );
            let hp = prove_batch_nullifier_insert_inner(
                &forged_idx_wit,
                BinTarget::Everyday80,
                [0x49; 32],
                false,
            )
            .expect("hostile prover emits proof bypassing honest pre-checks");
            assert!(
                verify_batch_nullifier_insert(&forged_idx_wit.statement, &hp, BinTarget::Everyday80).is_err(),
                "hostile forged next_free_idx proof MUST be unconditionally rejected by verifier"
            );
        }
    }

    #[test]
    fn sorted_gap_tree_grow_doubles_capacity_and_preserves_openings() {
        // Growing a genesis tree of depth `d` produces the exact root of `SortedGapTree::new(d + 1)`.
        for d in [1usize, 4, 16] {
            let mut grown = SortedGapTree::new(d).unwrap();
            let before_root = grown.root();
            grown.grow().unwrap();
            assert_eq!(grown.depth(), d + 1);
            assert_eq!(grown.capacity(), 1u64 << (d + 1));
            assert_eq!(grown.root(), hash_merkle_node(&before_root, &SortedGapTree::empty_subtree_hash(d)));
            assert_eq!(grown.root(), SortedGapTree::new(d + 1).unwrap().root());
        }

        // Fill a depth-2 tree (capacity 4 -> 3 nullifiers), grow to depth 3 -> 4, and keep inserting.
        let mut tree = SortedGapTree::new(2).unwrap();
        let mut inserted = Vec::new();
        for i in 1u64..=15 {
            let nf = digest50_from_u64(i * 1_000_003);
            if tree.next_free_idx() == tree.capacity() {
                let old_d = tree.depth();
                let old_r = tree.root();
                let old_paths: Vec<(u64, GapLeaf, Vec<Digest50>)> = (0..tree.next_free_idx())
                    .map(|idx| (idx, tree.leaf(idx), tree.merkle_path(idx)))
                    .collect();
                tree.grow().unwrap();
                assert_eq!(tree.depth(), old_d + 1);
                assert_eq!(tree.root(), hash_merkle_node(&old_r, &SortedGapTree::empty_subtree_hash(old_d)));
                // Every existing leaf's path gains `empty_subtree_hash(old_d)` as its top sibling.
                for (idx, leaf, mut old_path) in old_paths {
                    old_path.push(SortedGapTree::empty_subtree_hash(old_d));
                    assert_eq!(tree.merkle_path(idx), old_path);
                    assert_eq!(merkle_root_from_path(leaf.hash(), idx, &old_path), tree.root());
                }
            }
            let wit = tree.apply_batch(&[nf]).unwrap();
            assert_eq!(wit.post_root, tree.root());
            inserted.push(nf);
        }
        assert_eq!(tree.depth(), 4);
        assert_eq!(tree.next_free_idx(), 16);
        assert_eq!(tree.capacity(), 16);
        // Every inserted nullifier is present; every fresh probe has a valid Merkle opening against the grown root.
        for nf in &inserted {
            assert!(tree.contains_nullifier(nf));
            assert!(tree.find_containing_gap(nf).is_none());
        }
        for probe_i in 1u64..=16 {
            let probe = digest50_from_u64(probe_i * 1_000_003 - 1);
            let (idx, leaf) = tree.find_containing_gap(&probe).expect("fresh probe has containing gap");
            assert_eq!(cmp_digest50(&leaf.lo, &probe), Ordering::Less);
            assert_eq!(cmp_digest50(&probe, &leaf.hi), Ordering::Less);
            let path = tree.merkle_path(idx);
            assert_eq!(path.len(), 4);
            assert_eq!(merkle_root_from_path(leaf.hash(), idx, &path), tree.root());
        }

        // Growing at MAX_TREE_DEPTH refuses cleanly with TreeFull.
        let mut max_tree = SortedGapTree::new(MAX_TREE_DEPTH).unwrap();
        assert_eq!(max_tree.grow(), Err(GapNftError::TreeFull));
    }
}

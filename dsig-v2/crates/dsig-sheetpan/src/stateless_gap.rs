//! Stateless Utreexo-style Sorted-Gap Nullifier Accumulator (`48 B` Root + `4,096`-Delta-Ring),
//! Client Witness Fast-Forward, Stale-Snapshot Acceptance, and `nf[0..b]` Prefix-Sharded Gap Roots.
//!
//! # Architecture
//!
//! A full [`SortedGapTree`] retains every spent gap leaf `(lo, hi)` (`100 B` each), growing
//! linearly with the total number of historical nullifiers. A stateless validator instead holds
//! [`StatelessGapAccumulator`]:
//!
//! - One `48 B` [`BinDigest`] consensus root [`StatelessGapAccumulator::committed_gap_root`]
//!   (`TurboSHAKE256("GAP_ROOT48_V1" || merkle_root_50 || next_free_idx_le8)`), together with the
//!   matching `(committed_merkle_root, next_free_idx, seq)` header;
//! - One fixed-capacity [`DELTA_RING_CAPACITY`] (`4,096`) circular buffer [`DeltaRing`] storing the
//!   most recent `(seq, pre_gap_root, GapSplitRecord)` entries (`0` heap growth forever, whether
//!   `10^4` or `10^{10}` nullifiers have been spent).
//!
//! This closes both validator RAM bloat AND concurrent gap-split witness invalidation without any
//! epoch-archive double-wakeup vulnerability:
//!
//! 1. **Stale-Snapshot Acceptance (`StatelessGapAccumulator::verify_non_membership`):** a prover
//!    holding a [`GapWitness`] against historical `root_{seq - j}` (`0 <= j <= 4,096`) submits it
//!    directly; the stateless validator authenticates `wit` against `root_{seq - j}` in `O(depth)`
//!    and scans `nf != delta_ring[seq - j .. seq]` in `O(j)`. Two concurrent users splitting the
//!    same pre-state gap in the same block suffer **zero** witness invalidation.
//! 2. **Client Local Witness Fast-Forward (`GapWitness::fast_forward_batch`):** a client receiving
//!    published block [`GapBatchDelta`]s (extracted directly from [`BatchInsertWitness`]) rolls its
//!    own [`GapWitness`] forward locally in `O(j * depth)` hashes (updating only the single LCA
//!    sibling per slot update, or adopting the newly appended tail slot's sibling path if its own
//!    gap was split), reaching `j = 0` without ever querying an archive node.
//! 3. **`nf[0..b]` Prefix-Sharded Gap Roots ([`PrefixShardedGapAccumulator`]):** partitions the
//!    nullifier space deterministically by the low `b` bits of `nf` (`nf.toNat % 2^b`, matching
//!    `Dsig.Spine.StatelessGapAndClockWheel.shardOf`) into `2^b` independent `48 B` shard roots
//!    for horizontal parallel proving.

use core::cmp::Ordering;
use std::collections::BTreeMap;

use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest};
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_NFT_STATE, turboshake256};

use crate::sorted_gap_nft::{
    BatchInsertWitness, Digest50, GapLeaf, GapNftError, GapRun, KEY_MAX, KEY_MIN, MAX_TREE_DEPTH,
    SlotUpdateWitness, SortedGapTree, cmp_digest50, merkle_root_from_path, nft_state_digest,
};

/// Fixed ring-buffer window of recent nullifier delta records retained by a stateless validator.
pub const DELTA_RING_CAPACITY: usize = 4_096;

/// Maximum supported prefix-sharding width `b` (`2^12 = 4,096` independent shards).
pub const MAX_SHARD_PREFIX_BITS: u8 = 12;

const GAP_ROOT48_TAG: &[u8] = b"GAP_ROOT48_V1";
const SHARD_NODE_TAG: &[u8] = b"GAP_SHARD_NODE_V1";
const SHARD_SUPER_TAG: &[u8] = b"GAP_SHARD_ROOT_V1";

/// Compute the canonical `48 B` (384-bit QROM128) [`BinDigest`] gap-accumulator root binding
/// `(merkle_root, next_free_idx)`.
pub fn gap_root_48(merkle_root: &Digest50, next_free_idx: u64) -> BinDigest {
    let mut msg = [0u8; 13 + DIGEST_BYTES + 8];
    msg[..13].copy_from_slice(GAP_ROOT48_TAG);
    msg[13..13 + DIGEST_BYTES].copy_from_slice(merkle_root);
    msg[13 + DIGEST_BYTES..].copy_from_slice(&next_free_idx.to_le_bytes());
    let mut out = [0u8; BIN_DIGEST_BYTES];
    turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
    out
}

/// Deterministic `nf[0..b]` prefix-shard index (`nf.toNat % 2^b`, `0 <= prefix_bits <= 12`),
/// matching `Dsig.Spine.StatelessGapAndClockWheel.shardOf` bit-for-bit.
#[inline]
pub fn shard_index_for_nf(nf: &Digest50, prefix_bits: u8) -> Result<usize, StatelessGapError> {
    if prefix_bits > MAX_SHARD_PREFIX_BITS {
        return Err(StatelessGapError::InvalidPrefixBits(prefix_bits));
    }
    if prefix_bits == 0 {
        return Ok(0);
    }
    let low16 = (nf[0] as usize) | ((nf[1] as usize) << 8);
    Ok(low16 & ((1usize << prefix_bits) - 1))
}

/// Highest bit index `L` (`0..64`) where two distinct `u64` slot indices differ.
#[inline]
fn lca_level(a: u64, b: u64) -> usize {
    debug_assert_ne!(a, b);
    let diff = a ^ b;
    (63 - diff.leading_zeros()) as usize
}

/// Errors produced by stateless gap verification, client fast-forward, and prefix sharding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatelessGapError {
    InvalidDepth,
    InvalidPrefixBits(u8),
    InvalidShardIndex { shard: usize, num_shards: usize },
    WrongShard { expected: usize, got: usize },
    OutOfRangeNullifier,
    LeafNotLive,
    SlotOutOfBounds { slot: u64, next_free: u64 },
    NullifierOutsideGap,
    BadSiblingDepth { expected: usize, got: usize },
    MerkleRootMismatch,
    SnapshotInFuture { snapshot_seq: u64, current_seq: u64 },
    SnapshotTooOld { snapshot_seq: u64, oldest_retained_seq: u64 },
    NonBoundarySnapshot { snapshot_seq: u64 },
    SnapshotRootMismatch { snapshot_seq: u64 },
    AlreadySpentInDeltaRing { at_seq: u64 },
    BatchRejected(String),
    FastForwardSeqMismatch { expected: u64, got: u64 },
    FastForwardAlreadySpent,
    GapNft(GapNftError),
}

impl From<GapNftError> for StatelessGapError {
    fn from(e: GapNftError) -> Self {
        StatelessGapError::GapNft(e)
    }
}

/// Compact validator-retained record of one single nullifier gap split at sequence `seq`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GapSplitRecord {
    /// Pre-state gap slot narrowed in-place (`(lo, hi) -> (lo, nf)` for run head).
    pub split_slot: u64,
    /// Monotonic tail slot appended for this nullifier (`(nf, next_hi)`).
    pub new_slot: u64,
    /// Exact 400-bit (`50 B`) nullifier inserted by this split.
    pub nf: Digest50,
}

impl GapSplitRecord {
    const ZERO: Self = Self { split_slot: 0, new_slot: 0, nf: KEY_MIN };
}

/// One slot in the stateless validator's fixed-size [`DELTA_RING_CAPACITY`]-entry ring buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaRingEntry {
    /// Sequence index `s` (`0`-based) of the transition `s -> s + 1`.
    pub seq: u64,
    /// `48 B` [`BinDigest`] gap root at sequence `seq` (valid snapshot anchor iff `is_snapshot_boundary`).
    pub pre_gap_root: BinDigest,
    /// Split metadata and exact inserted nullifier.
    pub split: GapSplitRecord,
    /// `true` iff `seq` is a valid committed batch boundary where `pre_gap_root` is an authentic
    /// `PartitionsDomain` tree snapshot.
    pub is_snapshot_boundary: bool,
}

impl DeltaRingEntry {
    const EMPTY: Self = Self {
        seq: 0,
        pre_gap_root: [0u8; BIN_DIGEST_BYTES],
        split: GapSplitRecord::ZERO,
        is_snapshot_boundary: false,
    };
}

/// Fixed-capacity circular buffer of the most recent `N` [`DeltaRingEntry`] records (`0` heap
/// growth after construction).
#[derive(Clone, Debug)]
pub struct DeltaRing<const N: usize> {
    slots: Box<[DeltaRingEntry; N]>,
    len: usize,
    next_seq: u64,
}

impl<const N: usize> DeltaRing<N> {
    pub fn new() -> Self {
        Self::empty_at(0)
    }

    /// Only deltas appended from this absolute sequence onward are available.
    fn empty_at(next_seq: u64) -> Self {
        assert!(N > 0, "DeltaRing capacity must be positive");
        let slots = vec![DeltaRingEntry::EMPTY; N]
            .into_boxed_slice()
            .try_into()
            .expect("fixed DeltaRing length");
        Self { slots, len: 0, next_seq }
    }

    #[inline]
    pub const fn capacity(&self) -> usize {
        N
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Oldest retained sequence, or the next insertion sequence when empty.
    #[inline]
    pub fn oldest_seq(&self) -> u64 {
        self.next_seq.saturating_sub(self.len as u64)
    }

    /// Push the next contiguous entry (`entry.seq == self.next_seq`), overwriting the oldest
    /// slot once full with zero heap allocation.
    pub fn push(&mut self, entry: DeltaRingEntry) {
        debug_assert_eq!(entry.seq, self.next_seq);
        let idx = (entry.seq as usize) % N;
        self.slots[idx] = entry;
        self.next_seq += 1;
        if self.len < N {
            self.len += 1;
        }
    }

    /// Retrieve the retained entry for exact sequence `seq`, or `None` if evicted or in the future.
    #[inline]
    pub fn get_by_seq(&self, seq: u64) -> Option<&DeltaRingEntry> {
        if seq < self.oldest_seq() || seq >= self.next_seq {
            return None;
        }
        let e = &self.slots[(seq as usize) % N];
        debug_assert_eq!(e.seq, seq);
        Some(e)
    }

    /// Fixed resident byte size of the ring backing array (`N * size_of::<DeltaRingEntry>()`).
    #[inline]
    pub const fn backing_bytes() -> usize {
        N * core::mem::size_of::<DeltaRingEntry>()
    }
}

impl<const N: usize> Default for DeltaRing<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// Client-held non-membership witness proving `leaf.lo < nf < leaf.hi` against a committed
/// [`SortedGapTree`] snapshot at sequence `snapshot_seq`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GapWitness {
    pub snapshot_seq: u64,
    pub snapshot_merkle_root: Digest50,
    pub snapshot_next_free_idx: u64,
    pub slot: u64,
    pub leaf: GapLeaf,
    pub siblings: Vec<Digest50>,
}

impl GapWitness {
    /// Extract a [`GapWitness`] for an unspent nullifier `nf` directly from a full [`SortedGapTree`]
    /// at sequence `snapshot_seq`.
    pub fn from_tree(tree: &SortedGapTree, nf: &Digest50, snapshot_seq: u64) -> Result<Self, StatelessGapError> {
        if cmp_digest50(nf, &KEY_MIN) != Ordering::Greater || cmp_digest50(nf, &KEY_MAX) != Ordering::Less {
            return Err(StatelessGapError::OutOfRangeNullifier);
        }
        let (slot, leaf) = tree.find_containing_gap(nf).ok_or(StatelessGapError::NullifierOutsideGap)?;
        let siblings = tree.merkle_path(slot);
        Ok(Self {
            snapshot_seq,
            snapshot_merkle_root: tree.root(),
            snapshot_next_free_idx: tree.next_free_idx(),
            slot,
            leaf,
            siblings,
        })
    }

    /// The `48 B` [`BinDigest`] root commitment of this witness's snapshot.
    #[inline]
    pub fn snapshot_gap_root(&self) -> BinDigest {
        gap_root_48(&self.snapshot_merkle_root, self.snapshot_next_free_idx)
    }

    /// Check self-consistency of this witness for `nf` against its own `snapshot_merkle_root`.
    pub fn verify_against_snapshot(&self, depth: usize, nf: &Digest50) -> Result<(), StatelessGapError> {
        if cmp_digest50(nf, &KEY_MIN) != Ordering::Greater || cmp_digest50(nf, &KEY_MAX) != Ordering::Less {
            return Err(StatelessGapError::OutOfRangeNullifier);
        }
        if !self.leaf.is_live() {
            return Err(StatelessGapError::LeafNotLive);
        }
        if self.slot >= self.snapshot_next_free_idx {
            return Err(StatelessGapError::SlotOutOfBounds {
                slot: self.slot,
                next_free: self.snapshot_next_free_idx,
            });
        }
        if cmp_digest50(&self.leaf.lo, nf) != Ordering::Less || cmp_digest50(nf, &self.leaf.hi) != Ordering::Less {
            return Err(StatelessGapError::NullifierOutsideGap);
        }
        if self.siblings.len() != depth {
            return Err(StatelessGapError::BadSiblingDepth { expected: depth, got: self.siblings.len() });
        }
        let computed = merkle_root_from_path(self.leaf.hash(), self.slot, &self.siblings);
        if computed != self.snapshot_merkle_root {
            return Err(StatelessGapError::MerkleRootMismatch);
        }
        Ok(())
    }

    /// Update `self.siblings` across one single Merkle slot update `u` when `u.idx != self.slot`.
    fn apply_sibling_update(&mut self, u: &SlotUpdateWitness) -> Result<(), StatelessGapError> {
        if u.idx == self.slot {
            return Err(StatelessGapError::BatchRejected(
                "sibling update called on witness's own slot".into(),
            ));
        }
        let depth = self.siblings.len();
        if u.siblings.len() != depth {
            return Err(StatelessGapError::BadSiblingDepth { expected: depth, got: u.siblings.len() });
        }
        let level = lca_level(self.slot, u.idx);
        if level >= depth {
            return Err(StatelessGapError::BatchRejected(format!(
                "update index {} out of tree bounds for depth {}",
                u.idx, depth
            )));
        }
        self.siblings[level] = merkle_root_from_path(u.new_leaf.hash(), u.idx, &u.siblings[..level]);
        Ok(())
    }

    /// **Client Local Witness Fast-Forward (`O(batch_updates * depth)` hashes, zero tree storage):**
    /// Roll `self` forward across one committed [`GapBatchDelta`] without talking to an archive node.
    ///
    /// **100% Transactional:** validates the complete delta shape (non-empty runs, strict ordering,
    /// index bounds `< 2^depth`, sibling lengths, tail arithmetic) and executes on a staged copy;
    /// `self` is mutated **only** if final post-state snapshot verification succeeds.
    pub fn fast_forward_batch(&mut self, nf: &Digest50, delta: &GapBatchDelta) -> Result<(), StatelessGapError> {
        let depth = self.siblings.len();
        if depth == 0 || depth > MAX_TREE_DEPTH || delta.depth != depth {
            return Err(StatelessGapError::BadSiblingDepth { expected: depth, got: delta.depth });
        }
        if delta.start_seq != self.snapshot_seq {
            return Err(StatelessGapError::FastForwardSeqMismatch {
                expected: self.snapshot_seq,
                got: delta.start_seq,
            });
        }
        if delta.pre_merkle_root != self.snapshot_merkle_root
            || delta.pre_next_free_idx != self.snapshot_next_free_idx
        {
            return Err(StatelessGapError::MerkleRootMismatch);
        }
        if delta.nullifiers.is_empty() {
            return Err(StatelessGapError::BatchRejected("empty fast-forward delta".into()));
        }
        let cap = 1u64 << depth;
        let expected_post_next = delta
            .pre_next_free_idx
            .checked_add(delta.nullifiers.len() as u64)
            .ok_or_else(|| StatelessGapError::BatchRejected("next_free_idx overflow".into()))?;
        if expected_post_next > cap || delta.post_next_free_idx != expected_post_next {
            return Err(StatelessGapError::BatchRejected("invalid post_next_free_idx".into()));
        }
        if delta.nullifiers.iter().any(|k| k == nf) {
            return Err(StatelessGapError::FastForwardAlreadySpent);
        }

        // Upfront structural validation of every run & update before staging any mutation.
        let mut prev_hi: Option<Digest50> = None;
        let mut flat_nfs = Vec::with_capacity(delta.nullifiers.len());
        for run in &delta.runs {
            if run.nullifiers.is_empty() {
                return Err(StatelessGapError::BatchRejected("empty gap run in delta".into()));
            }
            if run.slot >= delta.pre_next_free_idx {
                return Err(StatelessGapError::BatchRejected("run slot >= pre_next_free_idx".into()));
            }
            if !run.pre_leaf.is_live() {
                return Err(StatelessGapError::BatchRejected("run pre_leaf is not live".into()));
            }
            if let Some(ph) = prev_hi {
                if cmp_digest50(&ph, &run.pre_leaf.lo) == Ordering::Greater {
                    return Err(StatelessGapError::BatchRejected("delta runs not disjoint/ordered".into()));
                }
            }
            prev_hi = Some(run.pre_leaf.hi);
            let mut prev_k = run.pre_leaf.lo;
            for &rn in &run.nullifiers {
                if cmp_digest50(&rn, &KEY_MIN) != Ordering::Greater
                    || cmp_digest50(&rn, &KEY_MAX) != Ordering::Less
                {
                    return Err(StatelessGapError::OutOfRangeNullifier);
                }
                if cmp_digest50(&prev_k, &rn) != Ordering::Less {
                    return Err(StatelessGapError::BatchRejected("delta run strict ordering violated".into()));
                }
                prev_k = rn;
                flat_nfs.push(rn);
            }
            if cmp_digest50(&prev_k, &run.pre_leaf.hi) != Ordering::Less {
                return Err(StatelessGapError::BatchRejected("delta run nullifier >= pre_leaf.hi".into()));
            }
        }
        if flat_nfs != delta.nullifiers {
            return Err(StatelessGapError::BatchRejected("delta runs mismatch nullifiers list".into()));
        }
        if delta.updates.len() != delta.runs.len() + delta.nullifiers.len() {
            return Err(StatelessGapError::BatchRejected("delta update count mismatch".into()));
        }
        for u in &delta.updates {
            if u.siblings.len() != depth {
                return Err(StatelessGapError::BadSiblingDepth { expected: depth, got: u.siblings.len() });
            }
            if u.idx >= cap {
                return Err(StatelessGapError::BatchRejected(format!(
                    "delta update index {} >= tree capacity {}",
                    u.idx, cap
                )));
            }
        }

        // Determine whether our gap `self.slot` was split by a run in this batch, and if so,
        // whether `nf` stays in `self.slot` (`None`) or migrates to `Some(target_tail_idx)`.
        let mut migrate_to_tail: Option<u64> = None;
        let mut cursor_tail = delta.pre_next_free_idx;
        for run in &delta.runs {
            let m = run.nullifiers.len() as u64;
            if run.slot == self.slot {
                if cmp_digest50(nf, &run.nullifiers[0]) == Ordering::Less {
                    migrate_to_tail = None;
                } else {
                    let mut chosen: Option<u64> = None;
                    for (k, &rn) in run.nullifiers.iter().enumerate() {
                        let next_hi = if k + 1 < run.nullifiers.len() {
                            run.nullifiers[k + 1]
                        } else {
                            run.pre_leaf.hi
                        };
                        if cmp_digest50(&rn, nf) == Ordering::Less && cmp_digest50(nf, &next_hi) == Ordering::Less {
                            chosen = Some(cursor_tail + k as u64);
                            break;
                        }
                    }
                    migrate_to_tail = Some(chosen.ok_or(StatelessGapError::NullifierOutsideGap)?);
                }
                break;
            }
            cursor_tail += m;
        }

        // Execute on a staged copy so any verification error leaves `self` completely untouched.
        let mut staged = self.clone();
        let mut migrated = migrate_to_tail.is_none();
        for u in &delta.updates {
            if !migrated {
                if Some(u.idx) == migrate_to_tail {
                    staged.slot = u.idx;
                    staged.leaf = u.new_leaf;
                    staged.siblings.clone_from(&u.siblings);
                    migrated = true;
                }
            } else if u.idx == staged.slot {
                staged.leaf = u.new_leaf;
            } else {
                staged.apply_sibling_update(u)?;
            }
        }
        if !migrated {
            return Err(StatelessGapError::BatchRejected("migration tail update missing from batch".into()));
        }

        staged.snapshot_seq = staged
            .snapshot_seq
            .checked_add(delta.nullifiers.len() as u64)
            .ok_or_else(|| StatelessGapError::BatchRejected("snapshot_seq overflow".into()))?;
        staged.snapshot_merkle_root = delta.post_merkle_root;
        staged.snapshot_next_free_idx = delta.post_next_free_idx;
        staged.verify_against_snapshot(depth, nf)?;
        *self = staged;
        Ok(())
    }

    /// Transactionally fast-forward across a contiguous stream of published block [`GapBatchDelta`]s.
    /// All-or-nothing: if any delta fails, `self` is completely unchanged.
    pub fn fast_forward_many(
        &mut self,
        nf: &Digest50,
        deltas: &[GapBatchDelta],
    ) -> Result<(), StatelessGapError> {
        let mut staged = self.clone();
        for d in deltas {
            staged.fast_forward_batch(nf, d)?;
        }
        *self = staged;
        Ok(())
    }
}

/// Published block-level split delta stream consumed by clients for local witness fast-forward
/// (never stored in validator RAM).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GapBatchDelta {
    pub start_seq: u64,
    pub depth: usize,
    pub pre_merkle_root: Digest50,
    pub post_merkle_root: Digest50,
    pub pre_next_free_idx: u64,
    pub post_next_free_idx: u64,
    pub nullifiers: Vec<Digest50>,
    pub runs: Vec<GapRun>,
    pub updates: Vec<SlotUpdateWitness>,
}

impl GapBatchDelta {
    /// Extract a [`GapBatchDelta`] directly from a [`BatchInsertWitness`] at `start_seq`.
    pub fn from_batch_witness(start_seq: u64, wit: &BatchInsertWitness) -> Self {
        Self {
            start_seq,
            depth: wit.statement.depth,
            pre_merkle_root: wit.pre_root,
            post_merkle_root: wit.post_root,
            pre_next_free_idx: wit.pre_next_free_idx,
            post_next_free_idx: wit.post_next_free_idx,
            nullifiers: wit.statement.nullifiers.clone(),
            runs: wit.runs.clone(),
            updates: wit.updates.clone(),
        }
    }
}

/// Result of a stateless non-membership check against [`StatelessGapAccumulator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedNonMembership {
    /// Distance `j = current_seq - witness.snapshot_seq` (`0` for fresh or fast-forwarded witness).
    pub staleness_deltas: u64,
    /// Number of delta-ring entries scanned (`== staleness_deltas`).
    pub delta_checks: usize,
}

/// Stateless validator nullifier accumulator holding ONLY the `48 B` committed root header plus a
/// fixed `4,096`-entry [`DeltaRing`] — zero [`SortedGapTree`] leaves in RAM forever.
#[derive(Clone, Debug)]
pub struct StatelessGapAccumulator {
    depth: usize,
    committed_gap_root: BinDigest,
    committed_merkle_root: Digest50,
    next_free_idx: u64,
    seq: u64,
    recent_delta_ring: DeltaRing<DELTA_RING_CAPACITY>,
}

impl StatelessGapAccumulator {
    /// Construct a genesis stateless accumulator matching `SortedGapTree::new(depth)`.
    pub fn new(depth: usize) -> Result<Self, StatelessGapError> {
        if depth == 0 || depth > MAX_TREE_DEPTH {
            return Err(StatelessGapError::InvalidDepth);
        }
        let genesis = SortedGapTree::new(depth)?;
        let committed_merkle_root = genesis.root();
        let next_free_idx = genesis.next_free_idx();
        let committed_gap_root = gap_root_48(&committed_merkle_root, next_free_idx);
        Ok(Self {
            depth,
            committed_gap_root,
            committed_merkle_root,
            next_free_idx,
            seq: 0,
            recent_delta_ring: DeltaRing::new(),
        })
    }

    /// Reconstruct a stateless accumulator directly from an authenticated snapshot header
    /// `(depth, committed_merkle_root, next_free_idx, seq)`. The header omits historical
    /// deltas, so witnesses from before `seq` must be refreshed.
    pub fn from_verified_snapshot(
        depth: usize,
        committed_merkle_root: Digest50,
        next_free_idx: u64,
        seq: u64,
    ) -> Result<Self, StatelessGapError> {
        if depth == 0 || depth > MAX_TREE_DEPTH {
            return Err(StatelessGapError::InvalidDepth);
        }
        let cap = 1u64 << depth;
        if next_free_idx == 0 || next_free_idx > cap {
            return Err(StatelessGapError::BatchRejected("snapshot next_free_idx out of bounds".into()));
        }
        Ok(Self {
            depth,
            committed_gap_root: gap_root_48(&committed_merkle_root, next_free_idx),
            committed_merkle_root,
            next_free_idx,
            seq,
            recent_delta_ring: DeltaRing::empty_at(seq),
        })
    }

    #[inline]
    pub fn depth(&self) -> usize {
        self.depth
    }

    /// Canonical `48 B` [`BinDigest`] root commitment of the current state.
    #[inline]
    pub fn committed_gap_root(&self) -> BinDigest {
        self.committed_gap_root
    }

    /// Exact `50 B` [`SortedGapTree`] Merkle root of the current state.
    #[inline]
    pub fn committed_merkle_root(&self) -> Digest50 {
        self.committed_merkle_root
    }

    #[inline]
    pub fn next_free_idx(&self) -> u64 {
        self.next_free_idx
    }

    /// Total number of nullifiers committed since genesis.
    #[inline]
    pub fn seq(&self) -> u64 {
        self.seq
    }

    #[inline]
    pub fn recent_delta_ring(&self) -> &DeltaRing<DELTA_RING_CAPACITY> {
        &self.recent_delta_ring
    }

    /// Exact resident RAM footprint of this validator's fixed-size state (constant independent of
    /// total nullifiers spent since genesis).
    pub fn fixed_ram_bytes(&self) -> usize {
        core::mem::size_of::<Self>() + DeltaRing::<DELTA_RING_CAPACITY>::backing_bytes()
    }

    /// Core `48 B` root + `4,096 × 48 B` digest-ring footprint (`196,656 B ≈ 192.05 KiB`).
    pub const fn compact_digest_ring_bytes() -> usize {
        BIN_DIGEST_BYTES + DELTA_RING_CAPACITY * BIN_DIGEST_BYTES
    }

    /// Verify a run-grouped [`BatchInsertWitness`] 100% statelessly against the current committed
    /// `(committed_merkle_root, next_free_idx)` and advance the accumulator + `DeltaRing` in place.
    ///
    /// Returns the published [`GapBatchDelta`] for downstream client fast-forward.
    pub fn apply_batch_witness(
        &mut self,
        wit: &BatchInsertWitness,
    ) -> Result<GapBatchDelta, StatelessGapError> {
        verify_batch_witness_stateless(
            self.depth,
            &self.committed_merkle_root,
            self.next_free_idx,
            wit,
        )?;

        let start_seq = self.seq;
        let pre_gap_root = self.committed_gap_root;
        let mut cursor_tail = self.next_free_idx;
        let mut first_in_batch = true;

        for run in &wit.runs {
            for &nf in &run.nullifiers {
                let entry_seq = self.seq;
                self.recent_delta_ring.push(DeltaRingEntry {
                    seq: entry_seq,
                    pre_gap_root,
                    split: GapSplitRecord {
                        split_slot: run.slot,
                        new_slot: cursor_tail,
                        nf,
                    },
                    is_snapshot_boundary: first_in_batch,
                });
                first_in_batch = false;
                self.seq += 1;
                cursor_tail += 1;
            }
        }

        self.committed_merkle_root = wit.post_root;
        self.next_free_idx = wit.post_next_free_idx;
        self.committed_gap_root = gap_root_48(&self.committed_merkle_root, self.next_free_idx);
        Ok(GapBatchDelta::from_batch_witness(start_seq, wit))
    }

    /// Advance the stateless accumulator after an external succinct ZK batch-insertion proof
    /// (e.g., `dsig-slab` `BatchInsertProof`) has already verified `(pre_root, pre_next_free) ->
    /// (post_merkle_root, post_next_free_idx)` for strictly sorted `sorted_nfs`.
    ///
    /// Preserves the constant-RAM `DeltaRing` stale-snapshot acceptance window (`<= 4,096` deltas)
    /// without storing any full `SortedGapTree`.
    pub fn apply_verified_root_transition(
        &mut self,
        post_merkle_root: Digest50,
        post_next_free_idx: u64,
        sorted_nfs: &[Digest50],
    ) -> Result<(), StatelessGapError> {
        if sorted_nfs.is_empty() {
            return Err(StatelessGapError::BatchRejected("empty nullifier batch".into()));
        }
        let expected_post = self
            .next_free_idx
            .checked_add(sorted_nfs.len() as u64)
            .ok_or_else(|| StatelessGapError::BatchRejected("next_free_idx overflow".into()))?;
        let cap = 1u64 << self.depth;
        if expected_post > cap || post_next_free_idx != expected_post {
            return Err(StatelessGapError::BatchRejected("post_next_free_idx mismatch".into()));
        }
        for (idx, nf) in sorted_nfs.iter().enumerate() {
            if cmp_digest50(nf, &KEY_MIN) != Ordering::Greater
                || cmp_digest50(nf, &KEY_MAX) != Ordering::Less
            {
                return Err(StatelessGapError::OutOfRangeNullifier);
            }
            if idx > 0 && cmp_digest50(&sorted_nfs[idx - 1], nf) != Ordering::Less {
                return Err(StatelessGapError::BatchRejected("nullifiers not strictly sorted".into()));
            }
        }
        let pre_gap_root = self.committed_gap_root;
        let mut cursor_tail = self.next_free_idx;
        for (idx, &nf) in sorted_nfs.iter().enumerate() {
            let entry_seq = self.seq;
            self.recent_delta_ring.push(DeltaRingEntry {
                seq: entry_seq,
                pre_gap_root,
                split: GapSplitRecord {
                    split_slot: 0,
                    new_slot: cursor_tail,
                    nf,
                },
                is_snapshot_boundary: idx == 0,
            });
            self.seq += 1;
            cursor_tail += 1;
        }
        self.committed_merkle_root = post_merkle_root;
        self.next_free_idx = post_next_free_idx;
        self.committed_gap_root = gap_root_48(&self.committed_merkle_root, self.next_free_idx);
        Ok(())
    }

    /// Check whether `nf` appears in the recent `4,096`-entry delta ring.
    pub fn contains_in_recent_delta_ring(&self, nf: &Digest50) -> bool {
        let oldest = self.recent_delta_ring.oldest_seq();
        for s in oldest..self.seq {
            if let Some(entry) = self.recent_delta_ring.get_by_seq(s) {
                if entry.split.nf == *nf {
                    return true;
                }
            }
        }
        false
    }

    /// **Stateless Non-Membership Verification with Stale-Snapshot Acceptance:**
    ///
    /// Verifies that `nf` is unspent at `self.seq` using a [`GapWitness`] anchored at any valid
    /// snapshot boundary `snapshot_seq ∈ [seq - 4096, seq]`:
    /// 1. Authenticates `wit` against `wit.snapshot_merkle_root` and checks `lo < nf < hi`;
    /// 2. Matches `wit.snapshot_gap_root()` against the committed `48 B` root at `snapshot_seq`;
    /// 3. Checks `nf != delta_ring[k].split.nf` for every `k ∈ snapshot_seq .. self.seq` in `O(j)`.
    pub fn verify_non_membership(
        &self,
        nf: &Digest50,
        wit: &GapWitness,
    ) -> Result<VerifiedNonMembership, StatelessGapError> {
        wit.verify_against_snapshot(self.depth, nf)?;

        if wit.snapshot_seq > self.seq {
            return Err(StatelessGapError::SnapshotInFuture {
                snapshot_seq: wit.snapshot_seq,
                current_seq: self.seq,
            });
        }

        if wit.snapshot_seq == self.seq {
            if wit.snapshot_gap_root() != self.committed_gap_root
                || wit.snapshot_merkle_root != self.committed_merkle_root
                || wit.snapshot_next_free_idx != self.next_free_idx
            {
                return Err(StatelessGapError::SnapshotRootMismatch {
                    snapshot_seq: wit.snapshot_seq,
                });
            }
            return Ok(VerifiedNonMembership { staleness_deltas: 0, delta_checks: 0 });
        }

        let oldest = self.recent_delta_ring.oldest_seq();
        if wit.snapshot_seq < oldest {
            return Err(StatelessGapError::SnapshotTooOld {
                snapshot_seq: wit.snapshot_seq,
                oldest_retained_seq: oldest,
            });
        }

        let anchor_entry = self
            .recent_delta_ring
            .get_by_seq(wit.snapshot_seq)
            .ok_or(StatelessGapError::SnapshotTooOld {
                snapshot_seq: wit.snapshot_seq,
                oldest_retained_seq: oldest,
            })?;
        if !anchor_entry.is_snapshot_boundary {
            return Err(StatelessGapError::NonBoundarySnapshot {
                snapshot_seq: wit.snapshot_seq,
            });
        }
        if wit.snapshot_gap_root() != anchor_entry.pre_gap_root {
            return Err(StatelessGapError::SnapshotRootMismatch {
                snapshot_seq: wit.snapshot_seq,
            });
        }

        let mut checks = 0usize;
        for s in wit.snapshot_seq..self.seq {
            let entry = self
                .recent_delta_ring
                .get_by_seq(s)
                .ok_or(StatelessGapError::SnapshotTooOld {
                    snapshot_seq: wit.snapshot_seq,
                    oldest_retained_seq: oldest,
                })?;
            checks += 1;
            if entry.split.nf == *nf {
                return Err(StatelessGapError::AlreadySpentInDeltaRing { at_seq: s });
            }
        }

        Ok(VerifiedNonMembership {
            staleness_deltas: self.seq - wit.snapshot_seq,
            delta_checks: checks,
        })
    }
}

/// Pure stateless verification of a run-grouped [`BatchInsertWitness`] against `(depth, pre_root,
/// pre_next_free)` without holding a [`SortedGapTree`].
pub fn verify_batch_witness_stateless(
    depth: usize,
    pre_root: &Digest50,
    pre_next_free: u64,
    wit: &BatchInsertWitness,
) -> Result<(), StatelessGapError> {
    if wit.statement.nullifiers.is_empty() {
        return Err(StatelessGapError::BatchRejected("empty nullifier batch".into()));
    }
    if depth == 0 || depth > MAX_TREE_DEPTH || wit.statement.depth != depth {
        return Err(StatelessGapError::InvalidDepth);
    }
    let expected_post_next = pre_next_free
        .checked_add(wit.statement.nullifiers.len() as u64)
        .ok_or_else(|| StatelessGapError::BatchRejected("next_free_idx overflow".into()))?;
    let cap = 1u64 << depth;
    if expected_post_next > cap {
        return Err(StatelessGapError::BatchRejected("tree capacity exceeded".into()));
    }
    if wit.pre_root != *pre_root
        || wit.pre_next_free_idx != pre_next_free
        || wit.post_next_free_idx != expected_post_next
    {
        return Err(StatelessGapError::BatchRejected("batch root or next_free_idx mismatch".into()));
    }
    if wit.statement.pre_state_digest != nft_state_digest(pre_root, pre_next_free)
        || wit.statement.post_state_digest != nft_state_digest(&wit.post_root, expected_post_next)
    {
        return Err(StatelessGapError::BatchRejected("NftStateDigest mismatch".into()));
    }

    let mut cur_root = *pre_root;
    let mut cur_tail = pre_next_free;
    let mut prev_hi: Option<Digest50> = None;
    let mut flat_nfs = Vec::with_capacity(wit.statement.nullifiers.len());
    let mut upd_idx = 0usize;

    for run in &wit.runs {
        if run.nullifiers.is_empty() {
            return Err(StatelessGapError::BatchRejected("empty gap run".into()));
        }
        if run.slot >= pre_next_free {
            return Err(StatelessGapError::BatchRejected("run slot >= pre_next_free".into()));
        }
        if !run.pre_leaf.is_live() {
            return Err(StatelessGapError::BatchRejected("pre_leaf is not live".into()));
        }
        if let Some(ph) = prev_hi {
            if cmp_digest50(&ph, &run.pre_leaf.lo) == Ordering::Greater {
                return Err(StatelessGapError::BatchRejected("runs are not disjoint/ordered".into()));
            }
        }
        prev_hi = Some(run.pre_leaf.hi);

        let mut prev_k = run.pre_leaf.lo;
        for &nf in &run.nullifiers {
            if cmp_digest50(&nf, &KEY_MIN) != Ordering::Greater
                || cmp_digest50(&nf, &KEY_MAX) != Ordering::Less
            {
                return Err(StatelessGapError::OutOfRangeNullifier);
            }
            if cmp_digest50(&prev_k, &nf) != Ordering::Less {
                return Err(StatelessGapError::BatchRejected("strict gap ordering violated".into()));
            }
            prev_k = nf;
            flat_nfs.push(nf);
        }
        if cmp_digest50(&prev_k, &run.pre_leaf.hi) != Ordering::Less {
            return Err(StatelessGapError::BatchRejected("nullifier >= pre_leaf.hi".into()));
        }

        let head = wit
            .updates
            .get(upd_idx)
            .ok_or_else(|| StatelessGapError::BatchRejected("missing head update".into()))?;
        upd_idx += 1;
        let expected_head = GapLeaf { lo: run.pre_leaf.lo, hi: run.nullifiers[0] };
        if head.idx != run.slot
            || head.old_leaf != run.pre_leaf
            || head.new_leaf != expected_head
            || head.old_root != cur_root
            || head.siblings.len() != depth
        {
            return Err(StatelessGapError::BatchRejected("head update mismatch".into()));
        }
        if merkle_root_from_path(head.old_leaf.hash(), head.idx, &head.siblings) != cur_root {
            return Err(StatelessGapError::MerkleRootMismatch);
        }
        let next_root = merkle_root_from_path(head.new_leaf.hash(), head.idx, &head.siblings);
        if next_root != head.new_root {
            return Err(StatelessGapError::MerkleRootMismatch);
        }
        cur_root = next_root;

        let m = run.nullifiers.len();
        for k in 0..m {
            let tail = wit
                .updates
                .get(upd_idx)
                .ok_or_else(|| StatelessGapError::BatchRejected("missing tail update".into()))?;
            upd_idx += 1;
            let next_hi = if k + 1 < m { run.nullifiers[k + 1] } else { run.pre_leaf.hi };
            let expected_tail = GapLeaf { lo: run.nullifiers[k], hi: next_hi };
            if tail.idx != cur_tail
                || tail.old_leaf != GapLeaf::EMPTY
                || tail.new_leaf != expected_tail
                || tail.old_root != cur_root
                || tail.siblings.len() != depth
            {
                return Err(StatelessGapError::BatchRejected("tail update mismatch".into()));
            }
            if merkle_root_from_path(tail.old_leaf.hash(), tail.idx, &tail.siblings) != cur_root {
                return Err(StatelessGapError::MerkleRootMismatch);
            }
            let next_root = merkle_root_from_path(tail.new_leaf.hash(), tail.idx, &tail.siblings);
            if next_root != tail.new_root {
                return Err(StatelessGapError::MerkleRootMismatch);
            }
            cur_root = next_root;
            cur_tail += 1;
        }
    }

    if upd_idx != wit.updates.len() {
        return Err(StatelessGapError::BatchRejected("trailing extra slot updates".into()));
    }
    if cur_tail != expected_post_next || cur_root != wit.post_root {
        return Err(StatelessGapError::MerkleRootMismatch);
    }
    if flat_nfs != wit.statement.nullifiers {
        return Err(StatelessGapError::BatchRejected("flattened nullifiers mismatch statement".into()));
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------
// Prefix-Sharded Gap Roots (`2^b` Independent `48 B` Shard Roots for Parallel Proving)
// ------------------------------------------------------------------------------------------------

fn hash_shard_pair(left: &BinDigest, right: &BinDigest) -> BinDigest {
    let mut msg = [0u8; 17 + 2 * BIN_DIGEST_BYTES];
    msg[..17].copy_from_slice(SHARD_NODE_TAG);
    msg[17..17 + BIN_DIGEST_BYTES].copy_from_slice(left);
    msg[17 + BIN_DIGEST_BYTES..].copy_from_slice(right);
    let mut out = [0u8; BIN_DIGEST_BYTES];
    turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
    out
}

/// Stateless validator holding `2^b` independent `48 B` [`StatelessGapAccumulator`] shards routed
/// deterministically by `nf[0..b]` (`shard_index_for_nf`) for horizontal parallel proving.
#[derive(Clone, Debug)]
pub struct PrefixShardedGapAccumulator {
    prefix_bits: u8,
    shards: Vec<StatelessGapAccumulator>,
}

impl PrefixShardedGapAccumulator {
    /// Create `2^prefix_bits` independent stateless gap accumulators, each of tree depth `depth`.
    pub fn new(prefix_bits: u8, depth: usize) -> Result<Self, StatelessGapError> {
        if prefix_bits > MAX_SHARD_PREFIX_BITS {
            return Err(StatelessGapError::InvalidPrefixBits(prefix_bits));
        }
        let count = 1usize << prefix_bits;
        let mut shards = Vec::with_capacity(count);
        for _ in 0..count {
            shards.push(StatelessGapAccumulator::new(depth)?);
        }
        Ok(Self { prefix_bits, shards })
    }

    #[inline]
    pub fn prefix_bits(&self) -> u8 {
        self.prefix_bits
    }

    #[inline]
    pub fn num_shards(&self) -> usize {
        self.shards.len()
    }

    pub fn shard(&self, shard: usize) -> Result<&StatelessGapAccumulator, StatelessGapError> {
        self.shards.get(shard).ok_or(StatelessGapError::InvalidShardIndex {
            shard,
            num_shards: self.shards.len(),
        })
    }

    /// Return all `2^b` independent `48 B` shard roots in canonical shard order `0..2^b`.
    pub fn shard_roots(&self) -> Vec<BinDigest> {
        self.shards.iter().map(|s| s.committed_gap_root()).collect()
    }

    /// Single `48 B` super-root Merkle commitment over all `2^b` independent `48 B` shard roots.
    pub fn super_root(&self) -> BinDigest {
        let mut level = self.shard_roots();
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.chunks_exact(2) {
                next.push(hash_shard_pair(&pair[0], &pair[1]));
            }
            level = next;
        }
        let mut msg = [0u8; 17 + 1 + BIN_DIGEST_BYTES];
        msg[..17].copy_from_slice(SHARD_SUPER_TAG);
        msg[17] = self.prefix_bits;
        msg[18..].copy_from_slice(&level[0]);
        let mut out = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }

    /// Apply a batch witness strictly scoped to `shard`, rejecting any nullifier whose `nf[0..b]`
    /// prefix does not equal `shard`.
    pub fn apply_shard_batch(
        &mut self,
        shard: usize,
        wit: &BatchInsertWitness,
    ) -> Result<GapBatchDelta, StatelessGapError> {
        let num_shards = self.shards.len();
        if shard >= num_shards {
            return Err(StatelessGapError::InvalidShardIndex { shard, num_shards });
        }
        for nf in &wit.statement.nullifiers {
            let got = shard_index_for_nf(nf, self.prefix_bits)?;
            if got != shard {
                return Err(StatelessGapError::WrongShard { expected: shard, got });
            }
        }
        self.shards[shard].apply_batch_witness(wit)
    }

    /// **100% Transactional** all-shards validator commit: stages every touched shard, verifies
    /// shard prefix routing and each batch witness, and commits all touched shards atomically
    /// only if every shard succeeds. On any error, all shard roots and sequence counters remain
    /// unchanged.
    pub fn apply_shard_batches(
        &mut self,
        batches: &BTreeMap<usize, BatchInsertWitness>,
    ) -> Result<BTreeMap<usize, GapBatchDelta>, StatelessGapError> {
        let num_shards = self.shards.len();
        let mut staged: Vec<(usize, StatelessGapAccumulator, GapBatchDelta)> =
            Vec::with_capacity(batches.len());
        for (&shard, wit) in batches {
            if shard >= num_shards {
                return Err(StatelessGapError::InvalidShardIndex { shard, num_shards });
            }
            for nf in &wit.statement.nullifiers {
                let got = shard_index_for_nf(nf, self.prefix_bits)?;
                if got != shard {
                    return Err(StatelessGapError::WrongShard { expected: shard, got });
                }
            }
            let mut shard_acc = self.shards[shard].clone();
            let delta = shard_acc.apply_batch_witness(wit)?;
            staged.push((shard, shard_acc, delta));
        }
        let mut deltas = BTreeMap::new();
        for (shard, shard_acc, delta) in staged {
            self.shards[shard] = shard_acc;
            deltas.insert(shard, delta);
        }
        Ok(deltas)
    }

    /// Verify non-membership of `nf` by routing deterministically to `shard_index_for_nf(nf, b)`.
    pub fn verify_non_membership(
        &self,
        nf: &Digest50,
        wit: &GapWitness,
    ) -> Result<(usize, VerifiedNonMembership), StatelessGapError> {
        let shard = shard_index_for_nf(nf, self.prefix_bits)?;
        let res = self.shards[shard].verify_non_membership(nf, wit)?;
        Ok((shard, res))
    }
}

/// Prover-side `2^b`-sharded [`SortedGapTree`] forest for parallel per-shard batch witnessing.
#[derive(Clone, Debug)]
pub struct PrefixShardedGapForest {
    prefix_bits: u8,
    trees: Vec<SortedGapTree>,
    seqs: Vec<u64>,
}

impl PrefixShardedGapForest {
    pub fn new(prefix_bits: u8, depth: usize) -> Result<Self, StatelessGapError> {
        if prefix_bits > MAX_SHARD_PREFIX_BITS {
            return Err(StatelessGapError::InvalidPrefixBits(prefix_bits));
        }
        let count = 1usize << prefix_bits;
        let mut trees = Vec::with_capacity(count);
        for _ in 0..count {
            trees.push(SortedGapTree::new(depth)?);
        }
        Ok(Self { prefix_bits, trees, seqs: vec![0; count] })
    }

    /// Current root and sequence number of shard `shard`.
    pub fn shard_state(&self, shard: usize) -> Result<(Digest50, u64), StatelessGapError> {
        let num_shards = self.trees.len();
        let tree = self
            .trees
            .get(shard)
            .ok_or(StatelessGapError::InvalidShardIndex { shard, num_shards })?;
        Ok((tree.root(), self.seqs[shard]))
    }

    pub fn witness_non_membership(&self, nf: &Digest50) -> Result<(usize, GapWitness), StatelessGapError> {
        let shard = shard_index_for_nf(nf, self.prefix_bits)?;
        let wit = GapWitness::from_tree(&self.trees[shard], nf, self.seqs[shard])?;
        Ok((shard, wit))
    }

    /// **100% Transactional** parallel batch preparation: partitions `nfs` by `nf[0..b]`, stages
    /// every touched shard's tree and sequence counter, produces and validates all per-shard
    /// [`BatchInsertWitness`]es, and commits all staged shards atomically **only** if every shard
    /// succeeds. On any error in any shard, zero shards are mutated.
    pub fn apply_parallel_batches(
        &mut self,
        nfs: &[Digest50],
    ) -> Result<BTreeMap<usize, BatchInsertWitness>, StatelessGapError> {
        let mut grouped: BTreeMap<usize, Vec<Digest50>> = BTreeMap::new();
        for &nf in nfs {
            let shard = shard_index_for_nf(&nf, self.prefix_bits)?;
            grouped.entry(shard).or_default().push(nf);
        }
        let mut staged: Vec<(usize, SortedGapTree, u64, BatchInsertWitness)> =
            Vec::with_capacity(grouped.len());
        for (shard, mut shard_nfs) in grouped {
            shard_nfs.sort_by(cmp_digest50);
            let mut staged_tree = self.trees[shard].clone();
            let wit = staged_tree.apply_batch(&shard_nfs)?;
            let next_seq = self.seqs[shard]
                .checked_add(shard_nfs.len() as u64)
                .ok_or_else(|| StatelessGapError::BatchRejected("shard sequence overflow".into()))?;
            staged.push((shard, staged_tree, next_seq, wit));
        }
        let mut witnesses = BTreeMap::new();
        for (shard, staged_tree, next_seq, wit) in staged {
            self.trees[shard] = staged_tree;
            self.seqs[shard] = next_seq;
            witnesses.insert(shard, wit);
        }
        Ok(witnesses)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sorted_gap_nft::digest50_from_u64;

    #[test]
    fn concurrent_same_gap_stale_snapshot_and_client_fast_forward() {
        let depth = 8;
        let mut prover_tree = SortedGapTree::new(depth).unwrap();
        let mut validator = StatelessGapAccumulator::new(depth).unwrap();

        // Seed initial tree with 2 spent nullifiers: gaps are (0, 100), (100, 500), (500, MAX).
        let seed_wit = prover_tree
            .apply_batch(&[digest50_from_u64(100), digest50_from_u64(500)])
            .unwrap();
        let _seed_delta = validator.apply_batch_witness(&seed_wit).unwrap();
        assert_eq!(validator.seq(), 2);

        // Two concurrent users BOTH generate non-membership witnesses against `root_2` inside
        // the EXACT SAME gap `(100, 500)`: Alice (`nf = 200`), Bob (`nf = 350`), Carol (`nf = 150`).
        let nf_alice = digest50_from_u64(200);
        let nf_bob = digest50_from_u64(350);
        let nf_carol = digest50_from_u64(150);
        let wit_alice = GapWitness::from_tree(&prover_tree, &nf_alice, validator.seq()).unwrap();
        let mut wit_bob = GapWitness::from_tree(&prover_tree, &nf_bob, validator.seq()).unwrap();
        let mut wit_carol = GapWitness::from_tree(&prover_tree, &nf_carol, validator.seq()).unwrap();

        // Alice commits first (splitting `(100, 500)` into `(100, 200)` and `(200, 500)`!).
        let batch1 = prover_tree.apply_batch(&[nf_alice]).unwrap();
        let delta1 = validator.apply_batch_witness(&batch1).unwrap();
        assert_eq!(validator.seq(), 3);

        // Path (b): Stale-Snapshot Acceptance!
        // Bob and Carol STILL hold their stale witnesses against `root_2` — ZERO re-witnessing!
        let v_bob = validator.verify_non_membership(&nf_bob, &wit_bob).unwrap();
        assert_eq!(v_bob, VerifiedNonMembership { staleness_deltas: 1, delta_checks: 1 });
        let v_carol = validator.verify_non_membership(&nf_carol, &wit_carol).unwrap();
        assert_eq!(v_carol, VerifiedNonMembership { staleness_deltas: 1, delta_checks: 1 });

        // Adversarial double-spend: Alice replays her stale `root_2` witness -> REJECTED!
        assert_eq!(
            validator.verify_non_membership(&nf_alice, &wit_alice),
            Err(StatelessGapError::AlreadySpentInDeltaRing { at_seq: 2 })
        );

        // Now a multi-run batch inserts `50` (in `(0, 100)`), `120` & `180` (in `(100, 200)`),
        // and `300` & `400` (in `(200, 500)`) — splitting BOTH Carol's and Bob's gaps in one block!
        let batch2 = prover_tree
            .apply_batch(&[
                digest50_from_u64(50),
                digest50_from_u64(120),
                digest50_from_u64(180),
                digest50_from_u64(300),
                digest50_from_u64(400),
            ])
            .unwrap();
        let delta2 = validator.apply_batch_witness(&batch2).unwrap();
        assert_eq!(validator.seq(), 8);

        // Path (b) still works across multiple blocks (`j = 6` deltas scanned)!
        let v_bob2 = validator.verify_non_membership(&nf_bob, &wit_bob).unwrap();
        assert_eq!(v_bob2, VerifiedNonMembership { staleness_deltas: 6, delta_checks: 6 });

        // Path (a): Client Local Witness Fast-Forward!
        // Bob (`350`, migrated into tail `(300, 400)`) and Carol (`150`, migrated into tail `(120, 180)`)
        // roll their own witnesses forward locally from `seq = 2` to `seq = 8` with ZERO tree access!
        wit_bob.fast_forward_many(&nf_bob, &[delta1.clone(), delta2.clone()]).unwrap();
        wit_carol.fast_forward_many(&nf_carol, &[delta1, delta2]).unwrap();
        assert_eq!(wit_bob.snapshot_seq, 8);
        assert_eq!(wit_bob.leaf, GapLeaf { lo: digest50_from_u64(300), hi: digest50_from_u64(400) });
        assert_eq!(wit_carol.snapshot_seq, 8);
        assert_eq!(wit_carol.leaf, GapLeaf { lo: digest50_from_u64(120), hi: digest50_from_u64(180) });

        // Fast-forwarded witnesses verify at `j = 0` (`0` delta-ring scans)!
        assert_eq!(
            validator.verify_non_membership(&nf_bob, &wit_bob).unwrap(),
            VerifiedNonMembership { staleness_deltas: 0, delta_checks: 0 }
        );
        assert_eq!(
            validator.verify_non_membership(&nf_carol, &wit_carol).unwrap(),
            VerifiedNonMembership { staleness_deltas: 0, delta_checks: 0 }
        );
    }

    #[test]
    fn delta_ring_resumes_at_snapshot_sequence() {
        let depth = 13;
        let mut tree = SortedGapTree::new(depth).unwrap();
        let unspent = digest50_from_u64(100_000);
        let old = GapWitness::from_tree(&tree, &unspent, 0).unwrap();
        tree.apply_batch(&[digest50_from_u64(1), digest50_from_u64(2)]).unwrap();
        let start = tree.next_free_idx() - 1;
        let mut resumed = StatelessGapAccumulator::from_verified_snapshot(
            depth, tree.root(), tree.next_free_idx(), start,
        ).unwrap();
        assert!(resumed.recent_delta_ring().is_empty());
        assert_eq!(resumed.recent_delta_ring().oldest_seq(), start);
        assert_eq!(
            resumed.verify_non_membership(&unspent, &old),
            Err(StatelessGapError::SnapshotTooOld { snapshot_seq: 0, oldest_retained_seq: start })
        );

        let at_snapshot = GapWitness::from_tree(&tree, &unspent, start).unwrap();
        let spent = digest50_from_u64(3);
        let replay = GapWitness::from_tree(&tree, &spent, start).unwrap();
        let first = tree.apply_batch(&[spent]).unwrap();
        assert_eq!(resumed.apply_batch_witness(&first).unwrap().start_seq, start);
        assert_eq!(
            resumed.verify_non_membership(&spent, &replay),
            Err(StatelessGapError::AlreadySpentInDeltaRing { at_seq: start })
        );

        // Fill the rest of the window through the other insertion path, using real tree roots.
        let capacity = DELTA_RING_CAPACITY as u64;
        let remaining: Vec<_> = (4..4 + capacity).map(digest50_from_u64).collect();
        let (last, fill) = remaining.split_last().unwrap();
        for batch in fill.chunks(64) {
            tree.apply_batch(batch).unwrap();
            resumed.apply_verified_root_transition(tree.root(), tree.next_free_idx(), batch).unwrap();
        }
        assert_eq!(resumed.verify_non_membership(&unspent, &at_snapshot).unwrap().staleness_deltas, capacity);
        resumed.apply_batch_witness(&tree.apply_batch(&[*last]).unwrap()).unwrap();
        assert_eq!(
            resumed.verify_non_membership(&unspent, &at_snapshot),
            Err(StatelessGapError::SnapshotTooOld { snapshot_seq: start, oldest_retained_seq: start + 1 })
        );
    }

    #[test]
    fn delta_ring_wraparound_constant_ram_and_too_old_rejection() {
        let depth = 13; // 8,192 leaves capacity (> 4,096 ring wraparound!)
        let mut prover_tree = SortedGapTree::new(depth).unwrap();
        let mut validator = StatelessGapAccumulator::new(depth).unwrap();
        let initial_ram = validator.fixed_ram_bytes();

        // Snapshot at genesis (`seq = 0`) for an unspent nullifier `nf_late = 100_000`.
        let nf_late = digest50_from_u64(100_000);
        let genesis_wit = GapWitness::from_tree(&prover_tree, &nf_late, 0).unwrap();

        // Insert 4,096 nullifiers in 64 blocks of 64 nullifiers (exact ring capacity!).
        let mut cur = 1u64;
        for _ in 0..64 {
            let batch_nfs: Vec<Digest50> = (0..64).map(|k| digest50_from_u64(cur + k)).collect();
            cur += 64;
            let bw = prover_tree.apply_batch(&batch_nfs).unwrap();
            validator.apply_batch_witness(&bw).unwrap();
        }
        assert_eq!(validator.seq(), 4_096);
        assert_eq!(validator.fixed_ram_bytes(), initial_ram, "validator RAM MUST stay strictly constant");

        // At exact boundary `j = 4096`, genesis witness is STILL accepted!
        let ok = validator.verify_non_membership(&nf_late, &genesis_wit).unwrap();
        assert_eq!(ok.staleness_deltas, 4_096);

        // One more insertion pushes `seq = 4097` -> `genesis_wit` (`seq = 0`) rolls off ring and is REJECTED!
        let extra = prover_tree.apply_batch(&[digest50_from_u64(cur)]).unwrap();
        validator.apply_batch_witness(&extra).unwrap();
        assert_eq!(validator.seq(), 4_097);
        assert_eq!(validator.fixed_ram_bytes(), initial_ram);
        assert_eq!(
            validator.verify_non_membership(&nf_late, &genesis_wit),
            Err(StatelessGapError::SnapshotTooOld { snapshot_seq: 0, oldest_retained_seq: 1 })
        );

        // Non-boundary sequence (`seq = 65` inside block `[64..128)`) is refused as a snapshot anchor!
        let mut fake_mid = genesis_wit;
        fake_mid.snapshot_seq = 65;
        assert_eq!(
            validator.verify_non_membership(&nf_late, &fake_mid),
            Err(StatelessGapError::NonBoundarySnapshot { snapshot_seq: 65 })
        );
    }

    #[test]
    fn prefix_sharded_gap_roots_parallel_proving_and_cross_shard_rejection() {
        let prefix_bits = 4; // 16 independent 48 B shard roots
        let depth = 6;
        let mut forest = PrefixShardedGapForest::new(prefix_bits, depth).unwrap();
        let mut sharded = PrefixShardedGapAccumulator::new(prefix_bits, depth).unwrap();
        assert_eq!(sharded.num_shards(), 16);
        assert_eq!(sharded.shard_roots().len(), 16);

        // Take pre-state witnesses for two nullifiers in different shards.
        let nf_s3 = digest50_from_u64(0x1003); // shard 3
        let nf_s7 = digest50_from_u64(0x1007); // shard 7
        let (s3, wit_s3) = forest.witness_non_membership(&nf_s3).unwrap();
        let (s7, wit_s7) = forest.witness_non_membership(&nf_s7).unwrap();
        assert_eq!(s3, 3);
        assert_eq!(s7, 7);

        let root_before = sharded.super_root();
        let batches = forest
            .apply_parallel_batches(&[
                digest50_from_u64(0x0013), // shard 3
                digest50_from_u64(0x0023), // shard 3
                digest50_from_u64(0x0017), // shard 7
                digest50_from_u64(0x001F), // shard 15
            ])
            .unwrap();
        assert_eq!(batches.len(), 3);

        // Cross-shard smuggling MUST fail: shard 3's batch rejected on shard 7!
        assert_eq!(
            sharded.apply_shard_batch(7, &batches[&3]),
            Err(StatelessGapError::WrongShard { expected: 7, got: 3 })
        );

        for (&shard, bw) in &batches {
            sharded.apply_shard_batch(shard, bw).unwrap();
        }
        assert_ne!(sharded.super_root(), root_before);

        // Stale non-membership checks route independently per shard!
        let (got_s3, res3) = sharded.verify_non_membership(&nf_s3, &wit_s3).unwrap();
        assert_eq!(got_s3, 3);
        assert_eq!(res3.staleness_deltas, 2);
        let (got_s7, res7) = sharded.verify_non_membership(&nf_s7, &wit_s7).unwrap();
        assert_eq!(got_s7, 7);
        assert_eq!(res7.staleness_deltas, 1);

        // Already-spent nullifier in shard 3 rejected!
        let spent_s3 = digest50_from_u64(0x0013);
        assert_eq!(
            sharded.verify_non_membership(&spent_s3, &wit_s3),
            Err(StatelessGapError::AlreadySpentInDeltaRing { at_seq: 0 })
        );
    }

    #[test]
    fn parallel_shard_batches_and_validator_commit_are_transactional_on_error() {
        let mut forest = PrefixShardedGapForest::new(3, 6).unwrap();
        let mut sharded = PrefixShardedGapAccumulator::new(3, 6).unwrap();

        // Seed shard 1 with one spent nullifier.
        let spent_s1 = digest50_from_u64(0x0011); // shard 1
        let seed = forest.apply_parallel_batches(&[spent_s1]).unwrap();
        sharded.apply_shard_batches(&seed).unwrap();

        let s0_before = forest.shard_state(0).unwrap();
        let s1_before = forest.shard_state(1).unwrap();
        let super_before = sharded.super_root();

        // Valid nullifier in shard 0 + already-spent nullifier in shard 1 MUST fail atomically!
        let valid_s0 = digest50_from_u64(0x0010); // shard 0
        assert!(forest.apply_parallel_batches(&[valid_s0, spent_s1]).is_err());
        assert_eq!(forest.shard_state(0).unwrap(), s0_before, "shard 0 must roll back on shard 1 error");
        assert_eq!(forest.shard_state(1).unwrap(), s1_before, "shard 1 must remain unchanged");

        // Duplicate nullifier inside shard 1 must also roll back shard 0.
        let dup_s1 = digest50_from_u64(0x0021);
        assert!(forest.apply_parallel_batches(&[valid_s0, dup_s1, dup_s1]).is_err());
        assert_eq!(forest.shard_state(0).unwrap(), s0_before);

        // Validator `apply_shard_batches` must also be atomic when a later shard fails.
        let mut bad_batches = forest.apply_parallel_batches(&[valid_s0, dup_s1]).unwrap();
        bad_batches.get_mut(&1).unwrap().post_root[0] ^= 0xFF;
        assert!(sharded.apply_shard_batches(&bad_batches).is_err());
        assert_eq!(sharded.super_root(), super_before);
        assert_eq!(sharded.shard(0).unwrap().seq(), 0);
        assert_eq!(sharded.shard(1).unwrap().seq(), 1);
    }

    #[test]
    fn fast_forward_is_transactional_and_rejects_malformed_deltas_without_panic() {
        let depth = 6;
        let mut tree = SortedGapTree::new(depth).unwrap();
        let nf_watch = digest50_from_u64(777);
        let orig_wit = GapWitness::from_tree(&tree, &nf_watch, 0).unwrap();

        let bw1 = tree.apply_batch(&[digest50_from_u64(100)]).unwrap();
        let delta1 = GapBatchDelta::from_batch_witness(0, &bw1);
        let bw2 = tree.apply_batch(&[digest50_from_u64(200)]).unwrap();
        let delta2 = GapBatchDelta::from_batch_witness(1, &bw2);

        // 1. Bogus post-root must fail AND leave witness completely unchanged!
        let mut wit = orig_wit.clone();
        let mut bogus_post = delta1.clone();
        bogus_post.post_merkle_root[0] ^= 0xAA;
        assert!(wit.fast_forward_batch(&nf_watch, &bogus_post).is_err());
        assert_eq!(wit, orig_wit, "failed fast-forward must not poison witness");

        // 2. Empty run targeting witness's slot must return Err, NOT panic!
        let mut empty_run = delta1.clone();
        empty_run.runs[0].nullifiers.clear();
        assert!(wit.fast_forward_batch(&nf_watch, &empty_run).is_err());
        assert_eq!(wit, orig_wit);

        // 3. Out-of-bounds update index (`>= 2^depth`) must return Err, NOT panic!
        let mut oob_upd = delta1.clone();
        oob_upd.updates[0].idx = 1u64 << depth;
        assert!(wit.fast_forward_batch(&nf_watch, &oob_upd).is_err());
        assert_eq!(wit, orig_wit);

        // 4. `fast_forward_many` must be all-or-nothing when delta 2 fails!
        let mut bad_delta2 = delta2.clone();
        bad_delta2.post_merkle_root[1] ^= 0x55;
        assert!(wit.fast_forward_many(&nf_watch, &[delta1.clone(), bad_delta2]).is_err());
        assert_eq!(wit, orig_wit, "failed fast_forward_many must roll back earlier deltas");

        // 5. Honest retry on the uncorrupted witness succeeds!
        wit.fast_forward_many(&nf_watch, &[delta1, delta2]).unwrap();
        assert_eq!(wit.snapshot_seq, 2);
        assert_eq!(wit.snapshot_merkle_root, tree.root());
    }
}

//! Run-grouped multi-insert Sorted-Gap Nullifier Tree (`SortedGapTree`) backed by `dsig-spine`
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
//! * **`dsig-spine` proof (`prove_batch_nullifier_insert` / `verify_batch_nullifier_insert`):**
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
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_LEAF, DOMAIN_NODE, hash_leaf, hash_node};
use dsig_field::rng::XofRng;
use dsig_spine::channel::{ChannelCo, ChannelPort, ChannelProof};
use dsig_spine::keccak::{KeccakCo, KeccakSponge1BlockCo, SpongeProof, Variant as KeccakVariant};
use dsig_spine::wiring::{Wiring, WiringProof};
use dsig_spine::word_ops::{
    BitAndEntry, ShiftOp, SimdWordAndCo, SimdWordAndProof, WordAndCo, WordAndProof, WordLin,
    WordSystem,
};
use dsig_spine::{Layout, SegId, SpineOpening, SpineProver, SpineVerifier};

/// 400-bit (`50`-byte) `TurboShake12` digest and nullifier key domain.
pub type Digest50 = dsig_field::keccak::Digest;

/// Minimum sentinel key `0`.
pub const KEY_MIN: Digest50 = [0x00; DIGEST_BYTES];
/// Maximum sentinel key `2^400 - 1`.
pub const KEY_MAX: Digest50 = [0xFF; DIGEST_BYTES];
/// Maximum supported Merkle tree depth (`2^40` leaves).
pub const MAX_TREE_DEPTH: usize = 40;

const PROTOCOL_GAP_NFT: &[u8] = b"panzk-zkvm/sorted-gap-nft/v1";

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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchInsertStatement {
    pub depth: usize,
    pub pre_root: Digest50,
    pub post_root: Digest50,
    pub pre_next_free_idx: u64,
    pub post_next_free_idx: u64,
    /// Strictly ascending block nullifiers `nf_0 < nf_1 < ... < nf_{B-1}`.
    pub nullifiers: Vec<Digest50>,
}

impl BatchInsertStatement {
    fn to_bytes(&self, run_lengths: &[usize]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.depth as u64).to_le_bytes());
        out.extend_from_slice(&self.pre_root);
        out.extend_from_slice(&self.post_root);
        out.extend_from_slice(&self.pre_next_free_idx.to_le_bytes());
        out.extend_from_slice(&self.post_next_free_idx.to_le_bytes());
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
        let statement = BatchInsertStatement {
            depth: self.depth,
            pre_root,
            post_root,
            pre_next_free_idx,
            post_next_free_idx,
            nullifiers: sorted_nfs.to_vec(),
        };
        Ok(BatchInsertWitness { statement, runs, updates })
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

    let w_pre_root = b.alloc_digest50();
    let w_post_root = b.alloc_digest50();
    let w_pre_next_free = b.alloc();
    let w_post_next_free = b.alloc();
    b.assert_low_bits(w_pre_next_free, depth);
    b.assert_le_u64_const(w_post_next_free, 1u64 << depth);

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

/// Complete `dsig-spine` proof of a run-grouped batch nullifier insertion into [`SortedGapTree`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchInsertProof {
    /// Contiguous target-gap run lengths `m_0, ..., m_{R-1}` (all `>= 1`, summing to `nullifiers.len()`).
    pub run_lengths: Vec<usize>,
    pub opening: SpineOpening,
    pub batch_logic: WordAndProof,
    pub merkle_step: SimdWordAndProof,
    pub leaf_keccak: SpongeProof,
    pub leaf_bridge: SimdWordAndProof,
    pub node_keccak: SpongeProof,
    pub node_bridge: SimdWordAndProof,
    pub update_chan: ChannelProof,
    pub hash_chan: ChannelProof,
    pub wiring: WiringProof,
}

struct GapSpinePlan {
    batch: BatchLogicSystem,
    step: MerkleStepSystem,
    leaf_bridge_sys: WordSystem,
    node_bridge_sys: WordSystem,
    step_lane_vars: usize,
    leaf_log_inst: usize,
    node_log_inst: usize,
    layout: Layout,
}

fn build_gap_spine_plan(depth: usize, run_lengths: &[usize]) -> Result<GapSpinePlan, GapNftError> {
    if depth == 0 || depth > MAX_TREE_DEPTH {
        return Err(GapNftError::InvalidDepth);
    }
    if run_lengths.is_empty() || run_lengths.contains(&0) {
        return Err(GapNftError::InvalidWitness("run_lengths must be non-empty positive counts".into()));
    }
    let total_nfs: usize = run_lengths.iter().sum();
    let num_updates = run_lengths.len() + total_nfs;
    let step_lane_vars = num_updates.next_power_of_two().trailing_zeros() as usize;
    let leaf_log_inst = (2 * num_updates).next_power_of_two().trailing_zeros() as usize;
    let node_log_inst = (2 * num_updates * depth).next_power_of_two().trailing_zeros() as usize;

    let batch = build_batch_logic_system(depth, run_lengths);
    let step = build_merkle_step_system(depth);
    let leaf_bridge_sys = build_hash_bridge_system(DOMAIN_LEAF);
    let node_bridge_sys = build_hash_bridge_system(DOMAIN_NODE);

    let layout = Layout::new(&[
        ("batch", WordAndCo::segment_vars(&batch.sys)),
        ("step", SimdWordAndCo::segment_vars(&step.sys, step_lane_vars)),
        ("leaf_k", KeccakCo::vars(1usize << leaf_log_inst)),
        ("leaf_b", SimdWordAndCo::segment_vars(&leaf_bridge_sys, leaf_log_inst)),
        ("node_k", KeccakCo::vars(1usize << node_log_inst)),
        ("node_b", SimdWordAndCo::segment_vars(&node_bridge_sys, node_log_inst)),
    ])
    .map_err(|e| GapNftError::Layout(format!("{e:?}")))?;

    Ok(GapSpinePlan {
        batch,
        step,
        leaf_bridge_sys,
        node_bridge_sys,
        step_lane_vars,
        leaf_log_inst,
        node_log_inst,
        layout,
    })
}

fn build_gap_channels(plan: &GapSpinePlan) -> Result<(ChannelCo, ChannelCo), GapNftError> {
    let map_e = |e| GapNftError::Layout(format!("channel: {e:?}"));
    let batch_seg = plan.layout.id("batch").unwrap();
    let step_seg = plan.layout.id("step").unwrap();
    let leaf_b_seg = plan.layout.id("leaf_b").unwrap();
    let node_b_seg = plan.layout.id("node_b").unwrap();

    let batch_wv = plan.batch.sys.transparent_word_vars();
    let step_wv = plan.step.sys.transparent_word_vars();
    let step_lanes = 1usize << plan.step_lane_vars;
    let bridge_wv = plan.leaf_bridge_sys.transparent_word_vars();

    let mut upd_emit = Vec::with_capacity(plan.batch.update_ports.len());
    for up in &plan.batch.update_ports {
        upd_emit.push(
            ChannelPort::from_word_layout(batch_seg, 1, batch_wv, up.en, 0, &up.tuple).map_err(map_e)?,
        );
    }
    let upd_recv = vec![
        ChannelPort::from_word_layout(
            step_seg,
            step_lanes,
            step_wv,
            plan.step.w_en,
            0,
            &plan.step.update_recv_tuple,
        )
        .map_err(map_e)?,
    ];
    let update_chan = ChannelCo::new(upd_emit, upd_recv).map_err(map_e)?;

    let mut hash_emit = Vec::with_capacity(plan.step.hash_emit_tuples.len());
    for ht in &plan.step.hash_emit_tuples {
        hash_emit.push(
            ChannelPort::from_word_layout(step_seg, step_lanes, step_wv, plan.step.w_en, 0, ht).map_err(map_e)?,
        );
    }
    let bt = bridge_tuple_words();
    let hash_recv = vec![
        ChannelPort::from_word_layout(leaf_b_seg, 1usize << plan.leaf_log_inst, bridge_wv, 0, 0, &bt)
            .map_err(map_e)?,
        ChannelPort::from_word_layout(node_b_seg, 1usize << plan.node_log_inst, bridge_wv, 0, 0, &bt)
            .map_err(map_e)?,
    ];
    let hash_chan = ChannelCo::new(hash_emit, hash_recv).map_err(map_e)?;
    Ok((update_chan, hash_chan))
}

fn build_gap_wiring(plan: &GapSpinePlan, stmt: &BatchInsertStatement) -> Result<Wiring, GapNftError> {
    let layout = &plan.layout;
    let mut w = Wiring::default();

    let batch_co = WordAndCo::new(layout, "batch", &plan.batch.sys)
        .map_err(|e| GapNftError::Layout(format!("batch co: {e:?}")))?;
    let pin_digest = |w: &mut Wiring, word_ids: [usize; 7], d: &Digest50| {
        let vals = digest50_to_words(d);
        for k in 0..7 {
            w.fix_word(batch_co.bit_position(layout, word_ids[k], 0), vals[k], 64);
        }
    };
    pin_digest(&mut w, plan.batch.w_pre_root, &stmt.pre_root);
    pin_digest(&mut w, plan.batch.w_post_root, &stmt.post_root);
    w.fix_word(batch_co.bit_position(layout, plan.batch.w_pre_next_free, 0), stmt.pre_next_free_idx, 64);
    w.fix_word(batch_co.bit_position(layout, plan.batch.w_post_next_free, 0), stmt.post_next_free_idx, 64);
    for (word_ids, nf) in plan.batch.w_nfs.iter().zip(&stmt.nullifiers) {
        pin_digest(&mut w, *word_ids, nf);
    }

    let wire_bridge = |w: &mut Wiring,
                       k_seg: SegId,
                       b_name: &str,
                       b_sys: &WordSystem,
                       log_inst: usize,
                       domain: u8|
     -> Result<(), GapNftError> {
        let instances = 1usize << log_inst;
        let keccak = KeccakSponge1BlockCo::new(KeccakVariant::TurboShake12, k_seg, instances, 100, domain)
            .map_err(|e| GapNftError::Layout(format!("keccak: {e:?}")))?;
        let bridge = SimdWordAndCo::new(layout, b_name, b_sys, log_inst)
            .map_err(|e| GapNftError::Layout(format!("bridge {b_name}: {e:?}")))?;
        for i in 0..instances {
            // Input: 12 full u64 words + low 32 bits of word 12 = 100 bytes; high 32 bits of word 12 = 0.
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

            // Output: 6 full u64 words + low 16 bits of word 6 = 50 bytes; high 48 bits of word 6 = 0.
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

    let leaf_k_seg = layout.id("leaf_k").unwrap();
    let node_k_seg = layout.id("node_k").unwrap();
    wire_bridge(&mut w, leaf_k_seg, "leaf_b", &plan.leaf_bridge_sys, plan.leaf_log_inst, DOMAIN_LEAF)?;
    wire_bridge(&mut w, node_k_seg, "node_b", &plan.node_bridge_sys, plan.node_log_inst, DOMAIN_NODE)?;

    Ok(w)
}

#[allow(clippy::too_many_arguments)]
fn fill_keccak_pair<'a>(
    layout: &Layout,
    k_seg: SegId,
    b_name: &str,
    b_sys: &'a WordSystem,
    log_inst: usize,
    domain: u8,
    ios: &[(Digest50, Digest50, Digest50)],
    table_words: &mut [u64],
) -> Result<(KeccakSponge1BlockCo, SimdWordAndCo<'a>), GapNftError> {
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
    Ok((keccak, bridge))
}

fn fill_digest50(buf: &mut [u64], ids: [usize; 7], d: &Digest50) {
    let vals = digest50_to_words(d);
    for k in 0..7 {
        buf[ids[k]] = vals[k];
    }
}

/// Generate a complete `dsig-spine` proof (`WordAndCo` + `SimdWordAndCo` + `KeccakSponge1BlockCo` +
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
        return Err(GapNftError::InvalidWitness("run_lengths sum does not match statement nullifiers".into()));
    }
    if witness.updates.len() != witness.runs.len() + total_nfs {
        return Err(GapNftError::InvalidWitness("update count mismatch".into()));
    }

    let plan = build_gap_spine_plan(stmt.depth, &run_lengths)?;
    let layout = &plan.layout;
    let mut table_words = vec![0u64; layout.words()];

    // 1. Fill `batch_logic` witness words.
    let batch_co = WordAndCo::new(layout, "batch", &plan.batch.sys)
        .map_err(|e| GapNftError::Prove(format!("batch co: {e:?}")))?;
    let mut batch_w = vec![0u64; plan.batch.sys.word_count];
    fill_digest50(&mut batch_w, plan.batch.w_pre_root, &stmt.pre_root);
    fill_digest50(&mut batch_w, plan.batch.w_post_root, &stmt.post_root);
    batch_w[plan.batch.w_pre_next_free] = stmt.pre_next_free_idx;
    batch_w[plan.batch.w_post_next_free] = stmt.post_next_free_idx;
    for (ids, nf) in plan.batch.w_nfs.iter().zip(&stmt.nullifiers) {
        fill_digest50(&mut batch_w, *ids, nf);
    }
    for (r_idx, run) in witness.runs.iter().enumerate() {
        batch_w[plan.batch.w_run_slot[r_idx]] = run.slot;
        fill_digest50(&mut batch_w, plan.batch.w_run_lo[r_idx], &run.pre_leaf.lo);
        fill_digest50(&mut batch_w, plan.batch.w_run_hi[r_idx], &run.pre_leaf.hi);
    }
    for (u_idx, upd) in witness.updates.iter().enumerate() {
        fill_digest50(&mut batch_w, plan.batch.w_update_new_roots[u_idx], &upd.new_root);
    }
    eval_derive_ops(&plan.batch.ops, &mut batch_w);
    if enforce_honest_check && !plan.batch.sys.eval_check(&batch_w) {
        return Err(GapNftError::InvalidWitness("batch_logic constraints not satisfied".into()));
    }
    batch_co.fill(layout, &batch_w, &mut table_words);

    // 2. Fill `merkle_step` SIMD lanes and collect all leaf & node Keccak invocations.
    let step_co = SimdWordAndCo::new(layout, "step", &plan.step.sys, plan.step_lane_vars)
        .map_err(|e| GapNftError::Prove(format!("step co: {e:?}")))?;
    let step_lanes = 1usize << plan.step_lane_vars;
    let mut step_lane_witnesses: Vec<Vec<u64>> = Vec::with_capacity(step_lanes);
    let mut leaf_hashes_io: Vec<(Digest50, Digest50, Digest50)> = Vec::with_capacity(2 * witness.updates.len());
    let mut node_hashes_io: Vec<(Digest50, Digest50, Digest50)> =
        Vec::with_capacity(2 * witness.updates.len() * stmt.depth);

    for l in 0..step_lanes {
        let mut lw = vec![0u64; plan.step.sys.word_count];
        if l < witness.updates.len() {
            let upd = &witness.updates[l];
            if upd.siblings.len() != stmt.depth {
                return Err(GapNftError::InvalidWitness("sibling path length != depth".into()));
            }
            lw[plan.step.w_en] = 1;
            lw[plan.step.w_idx] = upd.idx;
            fill_digest50(&mut lw, plan.step.w_old_lo, &upd.old_leaf.lo);
            fill_digest50(&mut lw, plan.step.w_old_hi, &upd.old_leaf.hi);
            fill_digest50(&mut lw, plan.step.w_new_lo, &upd.new_leaf.lo);
            fill_digest50(&mut lw, plan.step.w_new_hi, &upd.new_leaf.hi);
            fill_digest50(&mut lw, plan.step.w_old_root, &upd.old_root);
            fill_digest50(&mut lw, plan.step.w_new_root, &upd.new_root);

            let old_lh = upd.old_leaf.hash();
            let new_lh = upd.new_leaf.hash();
            fill_digest50(&mut lw, plan.step.w_old_leaf_h, &old_lh);
            fill_digest50(&mut lw, plan.step.w_new_leaf_h, &new_lh);
            leaf_hashes_io.push((upd.old_leaf.lo, upd.old_leaf.hi, old_lh));
            leaf_hashes_io.push((upd.new_leaf.lo, upd.new_leaf.hi, new_lh));

            let mut old_cur = old_lh;
            let mut new_cur = new_lh;
            for level in 0..stmt.depth {
                let sib = upd.siblings[level];
                fill_digest50(&mut lw, plan.step.w_sibs[level], &sib);
                let is_right = ((upd.idx >> level) & 1) == 1;
                let (ol, or) = if is_right { (sib, old_cur) } else { (old_cur, sib) };
                let (nl, nr) = if is_right { (sib, new_cur) } else { (new_cur, sib) };
                let old_p = hash_merkle_node(&ol, &or);
                let new_p = hash_merkle_node(&nl, &nr);
                fill_digest50(&mut lw, plan.step.w_old_parents[level], &old_p);
                fill_digest50(&mut lw, plan.step.w_new_parents[level], &new_p);
                node_hashes_io.push((ol, or, old_p));
                node_hashes_io.push((nl, nr, new_p));
                old_cur = old_p;
                new_cur = new_p;
            }
        }
        eval_derive_ops(&plan.step.ops, &mut lw);
        if enforce_honest_check && !plan.step.sys.eval_check(&lw) {
            return Err(GapNftError::InvalidWitness(format!("merkle_step lane {l} constraints not satisfied")));
        }
        step_lane_witnesses.push(lw);
    }
    step_co.fill(layout, &step_lane_witnesses, &mut table_words);

    // 3. Fill `leaf_keccak` + `leaf_bridge` and `node_keccak` + `node_bridge`.
    let (leaf_k_co, leaf_b_co) = fill_keccak_pair(
        layout,
        layout.id("leaf_k").unwrap(),
        "leaf_b",
        &plan.leaf_bridge_sys,
        plan.leaf_log_inst,
        DOMAIN_LEAF,
        &leaf_hashes_io,
        &mut table_words,
    )?;
    let (node_k_co, node_b_co) = fill_keccak_pair(
        layout,
        layout.id("node_k").unwrap(),
        "node_b",
        &plan.node_bridge_sys,
        plan.node_log_inst,
        DOMAIN_NODE,
        &node_hashes_io,
        &mut table_words,
    )?;

    let (update_chan, hash_chan) = build_gap_channels(&plan)?;
    let wiring = build_gap_wiring(&plan, stmt)?;

    let mut rng = XofRng::from_seed(seed);
    let mut t = BinTranscript::new(PROTOCOL_GAP_NFT);
    let stmt_bytes = stmt.to_bytes(&run_lengths);
    let mut sp = SpineProver::commit(layout.clone(), table_words, target, &stmt_bytes, &mut t)
        .map_err(|e| GapNftError::Prove(format!("spine commit: {e:?}")))?;

    let batch_logic = sp.run(&batch_co, &mut rng, &mut t).map_err(|e| GapNftError::Prove(format!("batch: {e:?}")))?;
    let merkle_step = sp.run(&step_co, &mut rng, &mut t).map_err(|e| GapNftError::Prove(format!("step: {e:?}")))?;
    let leaf_keccak = sp.run(&leaf_k_co, &mut rng, &mut t).map_err(|e| GapNftError::Prove(format!("leaf_k: {e:?}")))?;
    let leaf_bridge = sp.run(&leaf_b_co, &mut rng, &mut t).map_err(|e| GapNftError::Prove(format!("leaf_b: {e:?}")))?;
    let node_keccak = sp.run(&node_k_co, &mut rng, &mut t).map_err(|e| GapNftError::Prove(format!("node_k: {e:?}")))?;
    let node_bridge = sp.run(&node_b_co, &mut rng, &mut t).map_err(|e| GapNftError::Prove(format!("node_b: {e:?}")))?;
    let update_chan_p = sp
        .run(&update_chan, &mut rng, &mut t)
        .map_err(|e| GapNftError::Prove(format!("update_chan: {e:?}")))?;
    let hash_chan_p = sp
        .run(&hash_chan, &mut rng, &mut t)
        .map_err(|e| GapNftError::Prove(format!("hash_chan: {e:?}")))?;
    let wiring_p = sp.run(&wiring, &mut rng, &mut t).map_err(|e| GapNftError::Prove(format!("wiring: {e:?}")))?;
    let opening = sp.open(&mut t).map_err(|e| GapNftError::Prove(format!("open: {e:?}")))?;

    Ok(BatchInsertProof {
        run_lengths,
        opening,
        batch_logic,
        merkle_step,
        leaf_keccak,
        leaf_bridge,
        node_keccak,
        node_bridge,
        update_chan: update_chan_p,
        hash_chan: hash_chan_p,
        wiring: wiring_p,
    })
}

/// Verify a `dsig-spine` proof of a run-grouped sorted-gap nullifier batch insertion against `stmt`.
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
        return Err(GapNftError::Verify("run_lengths do not partition statement nullifiers".into()));
    }
    let plan = build_gap_spine_plan(stmt.depth, &proof.run_lengths)?;
    let layout = &plan.layout;

    let batch_co = WordAndCo::new(layout, "batch", &plan.batch.sys)
        .map_err(|e| GapNftError::Verify(format!("batch co: {e:?}")))?;
    let step_co = SimdWordAndCo::new(layout, "step", &plan.step.sys, plan.step_lane_vars)
        .map_err(|e| GapNftError::Verify(format!("step co: {e:?}")))?;
    let leaf_k_co = KeccakSponge1BlockCo::new(
        KeccakVariant::TurboShake12,
        layout.id("leaf_k").unwrap(),
        1usize << plan.leaf_log_inst,
        100,
        DOMAIN_LEAF,
    )
    .map_err(|e| GapNftError::Verify(format!("leaf_k: {e:?}")))?;
    let leaf_b_co = SimdWordAndCo::new(layout, "leaf_b", &plan.leaf_bridge_sys, plan.leaf_log_inst)
        .map_err(|e| GapNftError::Verify(format!("leaf_b: {e:?}")))?;
    let node_k_co = KeccakSponge1BlockCo::new(
        KeccakVariant::TurboShake12,
        layout.id("node_k").unwrap(),
        1usize << plan.node_log_inst,
        100,
        DOMAIN_NODE,
    )
    .map_err(|e| GapNftError::Verify(format!("node_k: {e:?}")))?;
    let node_b_co = SimdWordAndCo::new(layout, "node_b", &plan.node_bridge_sys, plan.node_log_inst)
        .map_err(|e| GapNftError::Verify(format!("node_b: {e:?}")))?;
    let (update_chan, hash_chan) = build_gap_channels(&plan)?;
    let wiring = build_gap_wiring(&plan, stmt)?;

    let mut t = BinTranscript::new(PROTOCOL_GAP_NFT);
    let stmt_bytes = stmt.to_bytes(&proof.run_lengths);
    let mut sv = SpineVerifier::new(layout.clone(), &proof.opening.commitment, target, &stmt_bytes, &mut t)
        .map_err(|e| GapNftError::Verify(format!("spine verifier init: {e:?}")))?;

    sv.run(&batch_co, &proof.batch_logic, &mut t)
        .map_err(|e| GapNftError::Verify(format!("batch: {e:?}")))?;
    sv.run(&step_co, &proof.merkle_step, &mut t)
        .map_err(|e| GapNftError::Verify(format!("step: {e:?}")))?;
    sv.run(&leaf_k_co, &proof.leaf_keccak, &mut t)
        .map_err(|e| GapNftError::Verify(format!("leaf_k: {e:?}")))?;
    sv.run(&leaf_b_co, &proof.leaf_bridge, &mut t)
        .map_err(|e| GapNftError::Verify(format!("leaf_b: {e:?}")))?;
    sv.run(&node_k_co, &proof.node_keccak, &mut t)
        .map_err(|e| GapNftError::Verify(format!("node_k: {e:?}")))?;
    sv.run(&node_b_co, &proof.node_bridge, &mut t)
        .map_err(|e| GapNftError::Verify(format!("node_b: {e:?}")))?;
    sv.run(&update_chan, &proof.update_chan, &mut t)
        .map_err(|e| GapNftError::Verify(format!("update_chan: {e:?}")))?;
    sv.run(&hash_chan, &proof.hash_chan, &mut t)
        .map_err(|e| GapNftError::Verify(format!("hash_chan: {e:?}")))?;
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

        // 1. Single insert into genesis gap `(0, MAX)` -> splits into `(0, 1000)` and `(1000, MAX)`.
        let nf_first = digest50_from_u64(1000);
        let wit1 = tree.apply_batch(&[nf_first]).unwrap();
        assert_eq!(wit1.runs.len(), 1);
        assert_eq!(wit1.updates.len(), 2); // 1 in-place + 1 append
        assert_eq!(wit1.statement.pre_root, genesis_root);
        assert_eq!(wit1.statement.pre_next_free_idx, 1);
        assert_eq!(wit1.statement.post_next_free_idx, 2);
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
        assert_eq!(wit4.statement.pre_next_free_idx, 2);
        assert_eq!(wit4.statement.post_next_free_idx, 6);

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
        let proof_mr = prove_batch_nullifier_insert(&wit_mr, BinTarget::Classical128, [0x33; 32]).unwrap();
        verify_batch_nullifier_insert(&wit_mr.statement, &proof_mr, BinTarget::Classical128).unwrap();

        // Wrong post_root rejected by verifier.
        let mut wrong_stmt = wit4.statement.clone();
        wrong_stmt.post_root[0] ^= 1;
        assert!(verify_batch_nullifier_insert(&wrong_stmt, &proof4, BinTarget::Classical128).is_err());
    }

    #[test]
    fn adversarial_rejections_duplicate_already_spent_and_wide_bracket_forgery() {
        let mut tree = SortedGapTree::new(4).unwrap();
        let n10 = digest50_from_u64(10);
        let n20 = digest50_from_u64(20);
        let n30 = digest50_from_u64(30);
        tree.apply_batch(&[n10, n30]).unwrap();
        // Live leaves are now: slot 0 = (0, 10), slot 1 = (10, 30), slot 2 = (30, MAX).

        // 1. Duplicate nullifier in-block (`nf_a == nf_b`) rejected by tree AND by circuit!
        assert_eq!(tree.apply_batch(&[n20, n20]), Err(GapNftError::DuplicateNullifier));
        {
            // Forge a witness bypassing `SortedGapTree::group_runs` with duplicate `[20, 20]` inside `(10, 30)`.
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
                    pre_root,
                    post_root,
                    pre_next_free_idx: 3,
                    post_next_free_idx: 5,
                    nullifiers: vec![n20, n20],
                },
                runs: vec![GapRun { slot: 1, pre_leaf: GapLeaf { lo: n10, hi: n30 }, nullifiers: vec![n20, n20] }],
                updates: vec![
                    SlotUpdateWitness { idx: 1, old_leaf: GapLeaf { lo: n10, hi: n30 }, new_leaf: upd0_new, siblings: sib0, old_root: pre_root, new_root: r1 },
                    SlotUpdateWitness { idx: 3, old_leaf: GapLeaf::EMPTY, new_leaf: upd1_new, siblings: sib1, old_root: r1, new_root: r2 },
                    SlotUpdateWitness { idx: 4, old_leaf: GapLeaf::EMPTY, new_leaf: upd2_new, siblings: sib2, old_root: r2, new_root: post_root },
                ],
            };
            assert!(
                prove_batch_nullifier_insert(&forged_wit, BinTarget::Classical128, [0x44; 32]).is_err(),
                "duplicate nullifier in-block MUST fail batch_logic strict < check"
            );
            if let Ok(hp) = prove_batch_nullifier_insert_inner(&forged_wit, BinTarget::Classical128, [0x44; 32], false) {
                assert!(
                    verify_batch_nullifier_insert(&forged_wit.statement, &hp, BinTarget::Classical128).is_err(),
                    "hostile duplicate nullifier proof MUST be rejected by verifier"
                );
            }
        }

        // 2. Already-spent nullifier (`nf == lo` or `nf == hi`) rejected by tree AND by circuit!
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
                    pre_root,
                    post_root,
                    pre_next_free_idx: 3,
                    post_next_free_idx: 4,
                    nullifiers: vec![spent_nf],
                },
                runs: vec![GapRun { slot: 1, pre_leaf: GapLeaf { lo: n10, hi: n30 }, nullifiers: vec![spent_nf] }],
                updates: vec![
                    SlotUpdateWitness { idx: 1, old_leaf: GapLeaf { lo: n10, hi: n30 }, new_leaf: upd0_new, siblings: sib0, old_root: pre_root, new_root: r1 },
                    SlotUpdateWitness { idx: 3, old_leaf: GapLeaf::EMPTY, new_leaf: upd1_new, siblings: sib1, old_root: r1, new_root: post_root },
                ],
            };
            assert!(
                prove_batch_nullifier_insert(&forged_wit, BinTarget::Classical128, [0x45; 32]).is_err(),
                "already-spent boundary ({label}) MUST be rejected by strict < check"
            );
            if let Ok(hp) = prove_batch_nullifier_insert_inner(&forged_wit, BinTarget::Classical128, [0x45; 32], false) {
                assert!(
                    verify_batch_nullifier_insert(&forged_wit.statement, &hp, BinTarget::Classical128).is_err(),
                    "hostile already-spent boundary ({label}) proof MUST be rejected by verifier"
                );
            }
        }

        // 3. Wide-bracket non-adjacent gap forgery: try to re-spend `n10` by pretending slot 0 holds
        //    non-adjacent wide gap `(KEY_MIN, n30)` instead of `(KEY_MIN, n10)`!
        //    `batch_logic` ordering `0 < 10 < 30` PASSES, so ONLY the Merkle authentication path
        //    (`merkle_step` + `KeccakSponge1BlockCo` + `ChannelCo`) catches the forgery!
        {
            let pre_root = tree.root();
            let wide_fake_leaf = GapLeaf { lo: KEY_MIN, hi: n30 };
            let sib0 = tree.merkle_path(0);
            let upd0_new = GapLeaf { lo: KEY_MIN, hi: n10 };
            // Compute the post-root as if slot 0 became `(0, 10)` and slot 3 became `(10, 30)`:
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
                    pre_root,
                    post_root,
                    pre_next_free_idx: 3,
                    post_next_free_idx: 4,
                    nullifiers: vec![n10],
                },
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
            // Even when a hostile prover bypasses local `eval_check` and emits a full `dsig-spine` proof,
            // `verify_batch_nullifier_insert` MUST reject it!
            if let Ok(hostile_proof) =
                prove_batch_nullifier_insert_inner(&forged_wide, BinTarget::Classical128, [0x47; 32], false)
            {
                assert!(
                    verify_batch_nullifier_insert(&forged_wide.statement, &hostile_proof, BinTarget::Classical128)
                        .is_err(),
                    "hostile wide-bracket non-adjacent gap proof MUST be rejected by verifier"
                );
            }
        }
    }
}

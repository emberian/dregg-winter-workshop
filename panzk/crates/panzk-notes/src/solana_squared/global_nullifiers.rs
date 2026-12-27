// SPDX-License-Identifier: AGPL-3.0-or-later
//! Global dynamic-depth sorted-gap nullifier tree (Lean `PanZk.Pool.GlobalNullifiers`).
//!
//! A shielded account whose nullifiers are published in the clear (`shielded_amm`,
//! `claim_run::shielded`, `note_out`) holds a single global dynamic-depth sorted-gap Merkle tree:
//!
//! * The validator's state ([`GlobalVerifier`], Lean `VState`) is three fields: `(depth, root, next)`,
//!   initialized to `(START_DEPTH = 16, genesis_root(16), 1)` (66 bytes total, constant forever).
//! * Every spend maps its 32-byte nullifier `nf` via [`global_nullifier`] (`DRG-GNF/v1`) into
//!   `(KEY_MIN, KEY_MAX)` and inserts it sequentially: proving `lo < x < hi` inside a live gap
//!   simultaneously proves `nf` was never spent and records it via `verify_single_insert`.
//! * When `next == 2^depth` and `depth < MAX_DEPTH` (`40`), the tree doubles in place in `O(1)` via
//!   `root' = hash_node(root, empty_subtree_hash(depth))` and `depth' = depth + 1`
//!   (Lean `growTree_preserves_honest`), without changing the account's verifying key.
//! * [`GlobalArchive`] uses persistent `Arc`-shared binary Merkle and AVL gap-index trees, so
//!   cloning a state (`stage`, `follow`, `GlobalSync::absorb`) is `O(1)` and each nullifier insertion
//!   allocates only `O(depth)` nodes (`~4 KiB` even at `1,000,000` lifetime spends, with old states
//!   still held).
//! * Quiet periods require zero epoch rollovers and zero catchup work.
//! * Note age never appears: every spend opens and updates the same global root, and `depth` depends
//!   only on the account's lifetime spend count.
//! * A frozen-vault exit ([`GlobalVerifier::accept_opened`], `dsig_solana_wire::note_out`) checks
//!   one interval opening per nullifier against `(depth, root, next)` — the same `Opening::check`
//!   at day 1 and after ten years.

use core::cmp::Ordering;
use std::sync::Arc;

use dsig_field::keccak::{
    cmp_digest50, digest50_framed as digest50, hash_leaf, hash_node, turboshake256,
};
use dsig_sheetpan::sorted_gap_nft::{
    BatchInsertStatement, BatchInsertWitness, Digest50, GapLeaf, GapRun, KEY_MAX, KEY_MIN,
    SlotUpdateWitness, merkle_root_from_path, nft_state_digest,
};

/// Initial Merkle depth of a global shielded nullifier tree (`2^16 = 65,536` leaves).
pub const START_DEPTH: usize = 16;
/// Maximum Merkle depth (`2^40 = 1,099,511,627,776` leaves; `2^40 - 1 = 1,099,511,627,775`
/// spendable nullifiers beyond the genesis sentinel, matching `SortedGapTree::MAX_TREE_DEPTH`).
pub const MAX_DEPTH: usize = dsig_sheetpan::sorted_gap_nft::MAX_TREE_DEPTH;

/// The nullifiers spent in one epoch, in the order they were spent: published in `/pool/buckets`
/// so wallets sync obliviously without naming any note.
pub type Bucket = Vec<[u8; 32]>;

/// Map a 32-byte public nullifier into the 400-bit sorted-gap key domain `(KEY_MIN, KEY_MAX)`:
/// `TurboSHAKE256("DRG-GNF/v1" || nf, 0x1F)` (42 bytes, 1 block), with the most-significant byte
/// (`out[49]`, little-endian order matching `cmp_digest50`) clamped into `1..=254`.
pub fn global_nullifier(nf: &[u8; 32]) -> Digest50 {
    let mut msg = [0u8; 42];
    msg[..10].copy_from_slice(b"DRG-GNF/v1");
    msg[10..].copy_from_slice(nf);
    let mut out = [0u8; 50];
    turboshake256(&msg, 0x1F, &mut out);
    out[49] = 1 + out[49] % 254;
    out
}

/// Root of an empty subtree of height `depth` (all leaves `GapLeaf::EMPTY = (0, 0)`).
pub fn empty_subtree_hash(depth: usize) -> Digest50 {
    let mut h = hash_leaf(&[0u8; 100]);
    for _ in 0..depth {
        h = hash_node(&h, &h);
    }
    h
}

/// Precomputed empty subtree hashes `zeros[h]` for heights `0..=MAX_DEPTH`.
fn zero_table() -> Arc<[Digest50; MAX_DEPTH + 1]> {
    let mut t = [[0u8; 50]; MAX_DEPTH + 1];
    t[0] = GapLeaf::EMPTY.hash();
    for h in 1..=MAX_DEPTH {
        t[h] = hash_node(&t[h - 1], &t[h - 1]);
    }
    Arc::new(t)
}

/// Root of the genesis sorted-gap tree at `depth` (single sentinel leaf `(KEY_MIN, KEY_MAX)` at slot `0`).
pub fn genesis_root(depth: usize) -> Digest50 {
    let sentinel = GapLeaf { lo: KEY_MIN, hi: KEY_MAX }.hash();
    let mut h = sentinel;
    let mut z = GapLeaf::EMPTY.hash();
    for _ in 0..depth {
        h = hash_node(&h, &z);
        z = hash_node(&z, &z);
    }
    h
}

/// One interval opening (Lean `Opening`): a gap leaf, its slot and its bottom-up sibling path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub idx: u64,
    pub leaf: GapLeaf,
    pub siblings: Vec<Digest50>,
}

impl Opening {
    /// Bytes of the opening as a witness: slot, leaf and path (`108 + 50 * depth`).
    pub fn witness_bytes(&self) -> usize {
        8 + 100 + 50 * self.siblings.len()
    }

    /// Lean `Opening.check`: `idx < 2^depth`, `siblings.len() == depth`, `lo < x < hi`,
    /// and the Merkle path hashes to `root`.
    pub fn check(&self, depth: usize, root: &Digest50, x: &Digest50) -> bool {
        depth <= MAX_DEPTH
            && self.idx < (1u64 << depth)
            && self.siblings.len() == depth
            && cmp_digest50(&self.leaf.lo, x) == Ordering::Less
            && cmp_digest50(x, &self.leaf.hi) == Ordering::Less
            && merkle_root_from_path(self.leaf.hash(), self.idx, &self.siblings) == *root
    }
}

/// Verify a single-nullifier run-grouped insertion witness (`SortedGapNft.verifyBatchInsert` for 1 key).
pub fn verify_single_insert(
    depth: usize,
    root: &Digest50,
    next: u64,
    x: &Digest50,
    w: &BatchInsertWitness,
) -> Option<(Digest50, u64)> {
    if depth > MAX_DEPTH
        || w.statement.depth != depth
        || w.pre_root != *root
        || w.pre_next_free_idx != next
        || w.statement.pre_state_digest != nft_state_digest(root, next)
    {
        return None;
    }
    let ([run], [head, app]) = (w.runs.as_slice(), w.updates.as_slice()) else {
        return None;
    };
    if run.nullifiers.as_slice() != [*x] || w.statement.nullifiers.as_slice() != [*x] {
        return None;
    }
    let pre = run.pre_leaf;
    if run.slot >= next
        || next >= (1u64 << depth)
        || cmp_digest50(&pre.lo, x) != Ordering::Less
        || cmp_digest50(x, &pre.hi) != Ordering::Less
    {
        return None;
    }
    let new_head = GapLeaf { lo: pre.lo, hi: *x };
    let new_tail = GapLeaf { lo: *x, hi: pre.hi };
    if head.idx != run.slot
        || head.old_leaf != pre
        || head.new_leaf != new_head
        || head.siblings.len() != depth
        || head.old_root != *root
        || merkle_root_from_path(pre.hash(), run.slot, &head.siblings) != *root
    {
        return None;
    }
    let cut = merkle_root_from_path(new_head.hash(), run.slot, &head.siblings);
    if head.new_root != cut
        || app.idx != next
        || app.old_leaf != GapLeaf::EMPTY
        || app.new_leaf != new_tail
        || app.siblings.len() != depth
        || app.old_root != cut
        || merkle_root_from_path(GapLeaf::EMPTY.hash(), next, &app.siblings) != cut
    {
        return None;
    }
    let post_root = merkle_root_from_path(new_tail.hash(), next, &app.siblings);
    let post_next = next + 1;
    if app.new_root != post_root
        || post_root != w.post_root
        || post_next != w.post_next_free_idx
        || w.statement.post_state_digest != nft_state_digest(&post_root, post_next)
    {
        return None;
    }
    Some((post_root, post_next))
}

/// Witness for spending one nullifier `nk` against the global tree: the single gap-split +
/// tail-append witness (evaluated at the post-growth depth if `next == 2^depth`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalSpend {
    pub nk: [u8; 32],
    pub insert: BatchInsertWitness,
}

impl GlobalSpend {
    /// Bytes of the L1 insertion witness (`108 + 100 * depth`).
    pub fn l1_witness_bytes(&self) -> usize {
        8 + 100 + 100 * self.insert.statement.depth
    }
}

/// Why a spend or frozen opening was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The tree reached `MAX_DEPTH` (`2^40` leaves) and cannot grow further.
    Full,
    /// Invalid gap-split or tail-append insertion witness (including already-spent nullifier).
    Insert,
    /// Invalid frozen-vault non-membership opening.
    Opening,
}

/// What a validator holds (Lean `PanZk.Pool.GlobalNullifiers.VState`): three words (`depth`,
/// `root`, `next`), 66 bytes total, constant forever.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalVerifier {
    start_depth: usize,
    max_depth: usize,
    depth: usize,
    root: Digest50,
    next: u64,
}

impl GlobalVerifier {
    /// Genesis verifier at `(START_DEPTH, MAX_DEPTH)`.
    pub fn new() -> Self {
        Self::with_bounds(START_DEPTH, MAX_DEPTH)
    }

    /// Genesis verifier with explicit `(start_depth, max_depth)` (useful for testing depth doubling
    /// at small depths such as `start_depth = 2`).
    pub fn with_bounds(start_depth: usize, max_depth: usize) -> Self {
        assert!(1 <= start_depth && start_depth <= max_depth && max_depth <= MAX_DEPTH);
        Self { start_depth, max_depth, depth: start_depth, root: genesis_root(start_depth), next: 1 }
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn root(&self) -> &Digest50 {
        &self.root
    }

    pub fn next(&self) -> u64 {
        self.next
    }

    pub fn start_depth(&self) -> usize {
        self.start_depth
    }

    pub fn max_depth(&self) -> usize {
        self.max_depth
    }

    /// What [`Self::commitment`] is of, in order: `depth_le8`, `root_50`, `next_le8` (66 bytes).
    pub fn committed(&self) -> [Vec<u8>; 3] {
        [(self.depth as u64).to_le_bytes().to_vec(), self.root.to_vec(), self.next.to_le_bytes().to_vec()]
    }

    /// 50-byte commitment `solana-squared.global-nullifiers/v1`.
    pub fn commitment(&self) -> Digest50 {
        digest50(
            b"solana-squared.global-nullifiers/v1",
            &[&(self.depth as u64).to_le_bytes(), &self.root, &self.next.to_le_bytes()],
        )
    }

    /// Double the tree in place if `next == 2^depth` (Lean `stepGrow`).
    fn maybe_grow(&mut self) -> Result<(), Refusal> {
        if self.next == (1u64 << self.depth) {
            if self.depth >= self.max_depth {
                return Err(Refusal::Full);
            }
            let e = empty_subtree_hash(self.depth);
            self.root = hash_node(&self.root, &e);
            self.depth += 1;
        }
        Ok(())
    }

    /// Verify and record one spend (Lean `stepInsertOne`): auto-grows when full, then checks
    /// `verify_single_insert` for `global_nullifier(&spend.nk)` and updates `(depth, root, next)`.
    pub fn spend(&mut self, spend: &GlobalSpend) -> Result<(), Refusal> {
        let mut next_state = self.clone();
        next_state.maybe_grow()?;
        let x = global_nullifier(&spend.nk);
        let (post_root, post_next) =
            verify_single_insert(next_state.depth, &next_state.root, next_state.next, &x, &spend.insert)
                .ok_or(Refusal::Insert)?;
        next_state.root = post_root;
        next_state.next = post_next;
        *self = next_state;
        Ok(())
    }

    /// Frozen-vault non-membership check (Lean `frozenAccepts`): verifies `o` opens a live gap
    /// (`o.idx < self.next`) containing `global_nullifier(nk)` against `(self.depth, self.root)`.
    pub fn accept_opened(&self, nk: &[u8; 32], o: &Opening) -> Result<(), Refusal> {
        if o.idx < self.next && o.check(self.depth, &self.root, &global_nullifier(nk)) {
            Ok(())
        } else {
            Err(Refusal::Opening)
        }
    }

    /// State image for `claim_run::shielded::View` (`depth: u64`, `root: [u64; 7]`, `next_nf: u64`, 72 bytes).
    pub fn l1_image(&self) -> Vec<u8> {
        let mut v = Vec::with_capacity(72);
        v.extend_from_slice(&(self.depth as u64).to_le_bytes());
        v.extend_from_slice(&self.root);
        v.extend_from_slice(&[0u8; 6]);
        v.extend_from_slice(&self.next.to_le_bytes());
        v
    }

    /// Verify and record `spend`, appending the L1 witness bytes `(slot, lo, hi, own_path, next_path)`
    /// (`108 + 100 * post_grow_depth` bytes) to `out`.
    pub fn l1_spend(&mut self, spend: &GlobalSpend, out: &mut Vec<u8>) -> Result<(), Refusal> {
        let ([run], [cut, next]) = (spend.insert.runs.as_slice(), spend.insert.updates.as_slice()) else {
            return Err(Refusal::Insert);
        };
        self.spend(spend)?;
        out.extend_from_slice(&run.slot.to_le_bytes());
        out.extend_from_slice(&run.pre_leaf.lo);
        out.extend_from_slice(&run.pre_leaf.hi);
        for d in &cut.siblings {
            out.extend_from_slice(d);
        }
        for d in &next.siblings {
            out.extend_from_slice(d);
        }
        Ok(())
    }

    /// Bytes that [`Self::l1_spend`] writes for one nullifier at the current depth (or `depth + 1`
    /// if the tree is about to double on the next spend).
    pub fn l1_spend_bytes(&self) -> usize {
        let d = if self.next == (1u64 << self.depth) && self.depth < self.max_depth {
            self.depth + 1
        } else {
            self.depth
        };
        8 + 100 + 100 * d
    }

    /// Worst-case bytes for `n` consecutive nullifiers starting from the current state (accounting
    /// for a possible depth doubling if `next + n > 2^depth`).
    pub fn l1_spend_bytes_for(&self, n: usize) -> usize {
        let mut d = self.depth;
        let mut cur = self.next;
        let mut total = 0usize;
        for _ in 0..n {
            if cur == (1u64 << d) && d < self.max_depth {
                d += 1;
            }
            total += 8 + 100 + 100 * d;
            cur = cur.saturating_add(1);
        }
        total
    }

    /// Serialize validator state (66 bytes: `depth_le8 || root_50 || next_le8`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(66);
        out.extend_from_slice(&(self.depth as u64).to_le_bytes());
        out.extend_from_slice(&self.root);
        out.extend_from_slice(&self.next.to_le_bytes());
        out
    }

    /// Deserialize validator state with default `(START_DEPTH, MAX_DEPTH)` bounds.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        Self::from_bytes_with_bounds(b, START_DEPTH, MAX_DEPTH)
    }

    /// Deserialize validator state with explicit `(start_depth, max_depth)` bounds.
    pub fn from_bytes_with_bounds(b: &[u8], start_depth: usize, max_depth: usize) -> Option<Self> {
        if start_depth == 0 || start_depth > max_depth || max_depth > MAX_DEPTH || b.len() != 66 {
            return None;
        }
        let depth = usize::try_from(u64::from_le_bytes(b[0..8].try_into().ok()?)).ok()?;
        let root: Digest50 = b[8..58].try_into().ok()?;
        let next = u64::from_le_bytes(b[58..66].try_into().ok()?);
        if depth < start_depth || depth > max_depth || next == 0 || next > (1u64 << depth) {
            return None;
        }
        Some(Self { start_depth, max_depth, depth, root, next })
    }
}

impl Default for GlobalVerifier {
    fn default() -> Self {
        Self::new()
    }
}

// --- Persistent copy-on-write Merkle + AVL sorted-gap index ---

#[derive(Debug)]
enum MerkleNode {
    Leaf(Digest50),
    Branch {
        hash: Digest50,
        left: Option<Arc<MerkleNode>>,
        right: Option<Arc<MerkleNode>>,
    },
}

#[inline]
fn merkle_hash_opt(node: Option<&Arc<MerkleNode>>, height: usize, zeros: &[Digest50]) -> Digest50 {
    match node.map(Arc::as_ref) {
        None => zeros[height],
        Some(MerkleNode::Leaf(h)) => *h,
        Some(MerkleNode::Branch { hash, .. }) => *hash,
    }
}

/// Path-copy `height + 1` nodes along `idx`, leaving all sibling subtrees shared via `Arc`.
fn merkle_set(
    node: Option<&Arc<MerkleNode>>,
    height: usize,
    idx: u64,
    leaf_hash: Digest50,
    zeros: &[Digest50],
) -> Arc<MerkleNode> {
    if height == 0 {
        return Arc::new(MerkleNode::Leaf(leaf_hash));
    }
    let (old_l, old_r) = match node.map(Arc::as_ref) {
        Some(MerkleNode::Branch { left, right, .. }) => (left.as_ref(), right.as_ref()),
        _ => (None, None),
    };
    let (new_l, new_r) = if (idx >> (height - 1)) & 1 == 0 {
        (Some(merkle_set(old_l, height - 1, idx, leaf_hash, zeros)), old_r.cloned())
    } else {
        (old_l.cloned(), Some(merkle_set(old_r, height - 1, idx, leaf_hash, zeros)))
    };
    let lh = merkle_hash_opt(new_l.as_ref(), height - 1, zeros);
    let rh = merkle_hash_opt(new_r.as_ref(), height - 1, zeros);
    Arc::new(MerkleNode::Branch { hash: hash_node(&lh, &rh), left: new_l, right: new_r })
}

/// Bottom-up sibling path for `idx` at `depth` (`siblings[0]` is at leaf level `0`).
fn merkle_path(
    mut cur: Option<&Arc<MerkleNode>>,
    depth: usize,
    idx: u64,
    zeros: &[Digest50],
) -> Vec<Digest50> {
    let mut sibs = Vec::with_capacity(depth);
    for height in (1..=depth).rev() {
        let (l, r) = match cur.map(Arc::as_ref) {
            Some(MerkleNode::Branch { left, right, .. }) => (left.as_ref(), right.as_ref()),
            _ => (None, None),
        };
        if (idx >> (height - 1)) & 1 == 0 {
            sibs.push(merkle_hash_opt(r, height - 1, zeros));
            cur = l;
        } else {
            sibs.push(merkle_hash_opt(l, height - 1, zeros));
            cur = r;
        }
    }
    sibs.reverse();
    sibs
}

/// Persistent AVL tree node indexing live sorted gaps `(lo, hi) -> idx`, keyed by `lo` in
/// little-endian [`cmp_digest50`] order.
#[derive(Debug)]
struct GapNode {
    lo: Digest50,
    hi: Digest50,
    idx: u64,
    height: u8,
    left: Option<Arc<GapNode>>,
    right: Option<Arc<GapNode>>,
}

#[inline]
fn gap_h(n: &Option<Arc<GapNode>>) -> u8 {
    n.as_ref().map_or(0, |x| x.height)
}

#[inline]
fn gap_mk(
    lo: Digest50,
    hi: Digest50,
    idx: u64,
    left: Option<Arc<GapNode>>,
    right: Option<Arc<GapNode>>,
) -> Arc<GapNode> {
    let height = 1 + gap_h(&left).max(gap_h(&right));
    Arc::new(GapNode { lo, hi, idx, height, left, right })
}

#[inline]
fn gap_bf(n: &GapNode) -> i8 {
    gap_h(&n.left) as i8 - gap_h(&n.right) as i8
}

fn gap_rot_right(y: &GapNode) -> Arc<GapNode> {
    let x = y.left.as_ref().expect("AVL right rotation requires left child");
    let new_y = gap_mk(y.lo, y.hi, y.idx, x.right.clone(), y.right.clone());
    gap_mk(x.lo, x.hi, x.idx, x.left.clone(), Some(new_y))
}

fn gap_rot_left(x: &GapNode) -> Arc<GapNode> {
    let y = x.right.as_ref().expect("AVL left rotation requires right child");
    let new_x = gap_mk(x.lo, x.hi, x.idx, x.left.clone(), y.left.clone());
    gap_mk(y.lo, y.hi, y.idx, Some(new_x), y.right.clone())
}

fn gap_balance(
    lo: Digest50,
    hi: Digest50,
    idx: u64,
    left: Option<Arc<GapNode>>,
    right: Option<Arc<GapNode>>,
) -> Arc<GapNode> {
    let bf = gap_h(&left) as i8 - gap_h(&right) as i8;
    if bf > 1 {
        let l = left.as_ref().expect("left heavy");
        let new_left = if gap_bf(l) < 0 { Some(gap_rot_left(l)) } else { left };
        gap_rot_right(&gap_mk(lo, hi, idx, new_left, right))
    } else if bf < -1 {
        let r = right.as_ref().expect("right heavy");
        let new_right = if gap_bf(r) > 0 { Some(gap_rot_right(r)) } else { right };
        gap_rot_left(&gap_mk(lo, hi, idx, left, new_right))
    } else {
        gap_mk(lo, hi, idx, left, right)
    }
}

/// Persistent AVL insert-or-update keyed by `lo` (allocates `O(log N)` nodes, sharing all other subtrees).
fn gap_upsert(
    node: &Option<Arc<GapNode>>,
    lo: Digest50,
    hi: Digest50,
    idx: u64,
) -> Arc<GapNode> {
    let Some(n) = node else {
        return gap_mk(lo, hi, idx, None, None);
    };
    match cmp_digest50(&lo, &n.lo) {
        Ordering::Equal => gap_mk(lo, hi, idx, n.left.clone(), n.right.clone()),
        Ordering::Less => {
            gap_balance(n.lo, n.hi, n.idx, Some(gap_upsert(&n.left, lo, hi, idx)), n.right.clone())
        }
        Ordering::Greater => {
            gap_balance(n.lo, n.hi, n.idx, n.left.clone(), Some(gap_upsert(&n.right, lo, hi, idx)))
        }
    }
}

/// Find the unique live gap `(lo, hi)` strictly containing `x` (`lo < x < hi`), in `O(log N)`
/// time with zero allocations. Returns `None` if `x` is already spent (lies on a boundary).
fn gap_find(mut cur: Option<&Arc<GapNode>>, x: &Digest50) -> Option<(u64, GapLeaf)> {
    while let Some(n) = cur {
        match cmp_digest50(x, &n.lo) {
            Ordering::Less | Ordering::Equal => cur = n.left.as_ref(),
            Ordering::Greater => match cmp_digest50(x, &n.hi) {
                Ordering::Less => return Some((n.idx, GapLeaf { lo: n.lo, hi: n.hi })),
                Ordering::Equal => return None,
                Ordering::Greater => cur = n.right.as_ref(),
            },
        }
    }
    None
}

/// Whoever keeps the full global sorted-gap tree (block producer, archive, or light wallet):
/// answers non-membership openings and produces single-nullifier insertion witnesses across
/// automatic depth doublings.
///
/// Cloning is `O(1)` (`Arc` refcount bumps) and each [`Self::insert`] copies only `O(depth)`
/// Merkle and AVL nodes, never the whole tree.
#[derive(Clone, Debug)]
pub struct GlobalArchive {
    max_depth: usize,
    depth: usize,
    next: u64,
    zeros: Arc<[Digest50; MAX_DEPTH + 1]>,
    merkle: Option<Arc<MerkleNode>>,
    gaps: Option<Arc<GapNode>>,
}

impl GlobalArchive {
    pub fn new() -> Self {
        Self::with_bounds(START_DEPTH, MAX_DEPTH)
    }

    pub fn with_bounds(start_depth: usize, max_depth: usize) -> Self {
        assert!(1 <= start_depth && start_depth <= max_depth && max_depth <= MAX_DEPTH);
        let zeros = zero_table();
        let sentinel = GapLeaf { lo: KEY_MIN, hi: KEY_MAX };
        let merkle = Some(merkle_set(None, start_depth, 0, sentinel.hash(), &*zeros));
        let gaps = Some(gap_mk(KEY_MIN, KEY_MAX, 0, None, None));
        Self { max_depth, depth: start_depth, next: 1, zeros, merkle, gaps }
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn root(&self) -> Digest50 {
        merkle_hash_opt(self.merkle.as_ref(), self.depth, &*self.zeros)
    }

    pub fn next(&self) -> u64 {
        self.next
    }

    /// Commitment matching [`GlobalVerifier::commitment`].
    pub fn commitment(&self) -> Digest50 {
        digest50(
            b"solana-squared.global-nullifiers/v1",
            &[&(self.depth as u64).to_le_bytes(), &self.root(), &self.next.to_le_bytes()],
        )
    }

    /// Whether `nk` has NOT been spent yet (`O(log N)`, zero allocations).
    pub fn is_unspent(&self, nk: &[u8; 32]) -> bool {
        gap_find(self.gaps.as_ref(), &global_nullifier(nk)).is_some()
    }

    /// Produce a non-membership opening for `nk` against the current root; `None` if spent.
    pub fn open(&self, nk: &[u8; 32]) -> Option<Opening> {
        let x = global_nullifier(nk);
        let (idx, leaf) = gap_find(self.gaps.as_ref(), &x)?;
        let siblings = merkle_path(self.merkle.as_ref(), self.depth, idx, &*self.zeros);
        Some(Opening { idx, leaf, siblings })
    }

    /// Insert `nk` into the global tree, automatically doubling depth in `O(1)` when
    /// `next == 2^depth` and `depth < max_depth`, returning the [`GlobalSpend`] witness for
    /// validators. Does not mutate `self` on refusal, and shares all untouched subtrees via `Arc`.
    pub fn insert(&mut self, nk: &[u8; 32]) -> Result<GlobalSpend, Refusal> {
        let x = global_nullifier(nk);
        let (slot, pre_leaf) = gap_find(self.gaps.as_ref(), &x).ok_or(Refusal::Insert)?;
        let need_grow = self.next == (1u64 << self.depth);
        if need_grow && self.depth >= self.max_depth {
            return Err(Refusal::Full);
        }
        if need_grow {
            let old_hash = self.root();
            let new_hash = hash_node(&old_hash, &self.zeros[self.depth]);
            self.merkle = Some(Arc::new(MerkleNode::Branch {
                hash: new_hash,
                left: self.merkle.clone(),
                right: None,
            }));
            self.depth += 1;
        }
        let depth = self.depth;
        let pre_root = self.root();
        let pre_next = self.next;

        // 1. Cut `(pre_leaf.lo, pre_leaf.hi)` -> `(pre_leaf.lo, x)` at `slot`.
        let head_sibs = merkle_path(self.merkle.as_ref(), depth, slot, &*self.zeros);
        let new_head = GapLeaf { lo: pre_leaf.lo, hi: x };
        let cut_merkle = merkle_set(self.merkle.as_ref(), depth, slot, new_head.hash(), &*self.zeros);
        let cut_root = merkle_hash_opt(Some(&cut_merkle), depth, &*self.zeros);

        // 2. Append `(x, pre_leaf.hi)` at `pre_next` (replacing `GapLeaf::EMPTY`).
        let app_sibs = merkle_path(Some(&cut_merkle), depth, pre_next, &*self.zeros);
        let new_tail = GapLeaf { lo: x, hi: pre_leaf.hi };
        let post_merkle = merkle_set(Some(&cut_merkle), depth, pre_next, new_tail.hash(), &*self.zeros);
        let post_root = merkle_hash_opt(Some(&post_merkle), depth, &*self.zeros);
        let post_next = pre_next + 1;

        // 3. Update persistent AVL gap index (`O(log N)` nodes copied).
        let g1 = gap_upsert(&self.gaps, pre_leaf.lo, x, slot);
        let g2 = gap_upsert(&Some(g1), x, pre_leaf.hi, pre_next);

        self.merkle = Some(post_merkle);
        self.gaps = Some(g2);
        self.next = post_next;

        let insert = BatchInsertWitness {
            statement: BatchInsertStatement {
                depth,
                pre_state_digest: nft_state_digest(&pre_root, pre_next),
                post_state_digest: nft_state_digest(&post_root, post_next),
                nullifiers: vec![x],
            },
            pre_root,
            post_root,
            pre_next_free_idx: pre_next,
            post_next_free_idx: post_next,
            runs: vec![GapRun { slot, pre_leaf, nullifiers: vec![x] }],
            updates: vec![
                SlotUpdateWitness {
                    idx: slot,
                    old_leaf: pre_leaf,
                    new_leaf: new_head,
                    siblings: head_sibs,
                    old_root: pre_root,
                    new_root: cut_root,
                },
                SlotUpdateWitness {
                    idx: pre_next,
                    old_leaf: GapLeaf::EMPTY,
                    new_leaf: new_tail,
                    siblings: app_sibs,
                    old_root: cut_root,
                    new_root: post_root,
                },
            ],
        };
        Ok(GlobalSpend { nk: *nk, insert })
    }

    /// Bytes of live gap leaves (`100 * next`).
    pub fn leaf_bytes(&self) -> usize {
        (self.next as usize) * 100
    }

    /// Test helper: build a cryptographically valid persistent tree with `target_next` live gaps
    /// (`target_next - 1` sorted dummy nullifiers) bottom-up in `O(target_next)` time, so depth
    /// doublings (`next = 65_536`) and large-scale persistent-sharing benchmarks (`next = 1_000_000`)
    /// run in under a second.
    #[cfg(not(target_arch = "wasm32"))]
    #[doc(hidden)]
    pub fn from_count_for_test(depth: usize, max_depth: usize, target_next: u64) -> Self {
        assert!(1 <= depth && depth <= max_depth && max_depth <= MAX_DEPTH);
        assert!(target_next >= 1 && target_next <= (1u64 << depth));
        let zeros = zero_table();
        let n = target_next as usize;
        // Build `n - 1` strictly increasing keys in `(KEY_MIN, KEY_MAX)` (byte 49 = 1, bytes 41..49 = le64(i+1)).
        let mut keys = Vec::with_capacity(n + 1);
        keys.push(KEY_MIN);
        for i in 1..n {
            let mut k = [0u8; 50];
            k[49] = 1;
            k[41..49].copy_from_slice(&(i as u64).to_le_bytes());
            keys.push(k);
        }
        keys.push(KEY_MAX);

        let mut gaps_vec: Vec<(Digest50, Digest50, u64)> = Vec::with_capacity(n);
        let mut level: Vec<Option<Arc<MerkleNode>>> = Vec::with_capacity(n);
        for i in 0..n {
            let (lo, hi) = (keys[i], keys[i + 1]);
            gaps_vec.push((lo, hi, i as u64));
            level.push(Some(Arc::new(MerkleNode::Leaf(GapLeaf { lo, hi }.hash()))));
        }

        // Bottom-up Merkle tree construction in O(n) hashes.
        for h in 0..depth {
            let next_len = level.len().div_ceil(2);
            let mut next_level = Vec::with_capacity(next_len);
            let mut it = level.into_iter();
            while let Some(left) = it.next() {
                let right = it.next().flatten();
                let lh = merkle_hash_opt(left.as_ref(), h, &*zeros);
                let rh = merkle_hash_opt(right.as_ref(), h, &*zeros);
                next_level.push(Some(Arc::new(MerkleNode::Branch {
                    hash: hash_node(&lh, &rh),
                    left,
                    right,
                })));
            }
            level = next_level;
        }
        let merkle = level.into_iter().next().flatten();

        // Bottom-up perfectly balanced AVL tree construction in O(n).
        fn build_avl(slice: &[(Digest50, Digest50, u64)]) -> Option<Arc<GapNode>> {
            if slice.is_empty() {
                return None;
            }
            let mid = slice.len() / 2;
            let (lo, hi, idx) = slice[mid];
            Some(gap_mk(lo, hi, idx, build_avl(&slice[..mid]), build_avl(&slice[mid + 1..])))
        }
        let gaps = build_avl(&gaps_vec);

        Self { max_depth, depth, next: target_next, zeros, merkle, gaps }
    }
}

impl Default for GlobalArchive {
    fn default() -> Self {
        Self::new()
    }
}

/// Wallet-side oblivious nullifier sync over `GET /pool/buckets?from=<epoch>&to=<epoch>`.
///
/// The wallet fetches whole epoch buckets starting from [`Self::from`] (revealing only when it
/// last synced, never which notes it owns), inserts all spent nullifiers into its single local
/// persistent [`GlobalArchive`], and accepts the update only when its `(depth, root, next)` matches
/// the certified `solana-squared.global-nullifiers/v1` commitment in `notes_hex`.
/// Empty quiet epochs do zero hashing and zero allocations, and `closed.clone()` is `O(1)`.
#[derive(Clone, Debug)]
pub struct GlobalSync {
    closed_epoch: u64,
    closed: GlobalArchive,
    now_epoch: u64,
    now: GlobalArchive,
}

impl GlobalSync {
    pub fn starting(first_epoch: u64) -> Self {
        Self::starting_with_bounds(START_DEPTH, MAX_DEPTH, first_epoch)
    }

    pub fn starting_with_bounds(start_depth: usize, max_depth: usize, first_epoch: u64) -> Self {
        let a = GlobalArchive::with_bounds(start_depth, max_depth);
        Self { closed_epoch: first_epoch, closed: a.clone(), now_epoch: first_epoch, now: a }
    }

    /// Epoch to request from next (`/pool/buckets?from=<epoch>`).
    pub fn from(&self) -> u64 {
        self.closed_epoch
    }

    /// Epoch of the latest verified snapshot.
    pub fn epoch(&self) -> u64 {
        self.now_epoch
    }

    /// Absorb `buckets` for epochs `self.from()..=self.from() + buckets.len() - 1`, verifying the
    /// resulting commitment against `commitment`. Leaves `self` unchanged on any mismatch.
    pub fn absorb(&mut self, buckets: &[Bucket], commitment: &Digest50) -> Result<(), String> {
        let (last, before) = buckets.split_last().ok_or("no epoch")?;
        let mut cur = self.closed.clone();
        for nfs in before {
            for nf in nfs {
                cur.insert(nf).map_err(|e| format!("a nullifier no validator recorded: {e:?}"))?;
            }
        }
        let next_closed = (!before.is_empty()).then(|| cur.clone());
        for nf in last {
            cur.insert(nf).map_err(|e| format!("a nullifier no validator recorded: {e:?}"))?;
        }
        if cur.commitment() != *commitment {
            return Err("not the nullifiers of the validator's state".into());
        }
        if let Some(c) = next_closed {
            self.closed = c;
            self.closed_epoch += before.len() as u64;
        }
        self.now = cur;
        self.now_epoch = self.closed_epoch;
        Ok(())
    }

    /// Whether `nk` is unspent (`O(log N)`, zero allocations).
    pub fn has_history_for_key(&self, nk: &[u8; 32]) -> bool {
        self.now.is_unspent(nk)
    }

    /// Extract a verified frozen-vault opening for `nk` (`None` if spent).
    pub fn history(&self, nk: &[u8; 32]) -> Option<Opening> {
        self.now.open(nk)
    }

    pub fn archive(&self) -> &GlobalArchive {
        &self.now
    }
}

// --- Wire serialization for `GlobalSpend` ---

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (a, rest) = self.0.split_first_chunk::<N>()?;
        self.0 = rest;
        Some(*a)
    }

    fn u32(&mut self) -> Option<u32> {
        self.take().map(u32::from_le_bytes)
    }

    fn u64(&mut self) -> Option<u64> {
        self.take().map(u64::from_le_bytes)
    }

    fn digests(&mut self, exact: usize) -> Option<Vec<Digest50>> {
        if exact > MAX_DEPTH || self.0.len() < 50 * exact {
            return None;
        }
        (0..exact).map(|_| self.take()).collect()
    }
}

/// Compact wire encoding of a [`GlobalSpend`]: `nk (32) || depth (u32) || pre_root (50) ||
/// post_root (50) || pre_next (8) || slot (8) || lo (50) || hi (50) || own_path (50*d) ||
/// next_path (50*d)`.
pub fn global_spend_to_bytes(s: &GlobalSpend) -> Vec<u8> {
    let w = &s.insert;
    let ([run], [head, app]) = (w.runs.as_slice(), w.updates.as_slice()) else {
        return Vec::new();
    };
    let d = w.statement.depth;
    let mut out = Vec::with_capacity(32 + 4 + 50 + 50 + 8 + 8 + 100 + 100 * d);
    out.extend_from_slice(&s.nk);
    out.extend_from_slice(&(d as u32).to_le_bytes());
    out.extend_from_slice(&w.pre_root);
    out.extend_from_slice(&w.post_root);
    out.extend_from_slice(&w.pre_next_free_idx.to_le_bytes());
    out.extend_from_slice(&run.slot.to_le_bytes());
    out.extend_from_slice(&run.pre_leaf.lo);
    out.extend_from_slice(&run.pre_leaf.hi);
    for sib in &head.siblings {
        out.extend_from_slice(sib);
    }
    for sib in &app.siblings {
        out.extend_from_slice(sib);
    }
    out
}

/// Decode [`global_spend_to_bytes`] back into a [`GlobalSpend`].
pub fn global_spend_from_bytes(b: &[u8]) -> Option<GlobalSpend> {
    let mut r = Bytes(b);
    let nk: [u8; 32] = r.take()?;
    let depth = r.u32()? as usize;
    if depth == 0 || depth > MAX_DEPTH {
        return None;
    }
    let pre_root: Digest50 = r.take()?;
    let post_root: Digest50 = r.take()?;
    let pre_next = r.u64()?;
    let post_next = pre_next.checked_add(1)?;
    let slot = r.u64()?;
    let pre_leaf = GapLeaf { lo: r.take()?, hi: r.take()? };
    let own_sibs = r.digests(depth)?;
    let next_sibs = r.digests(depth)?;
    if !r.0.is_empty() {
        return None;
    }
    let x = global_nullifier(&nk);
    let new_head = GapLeaf { lo: pre_leaf.lo, hi: x };
    let new_tail = GapLeaf { lo: x, hi: pre_leaf.hi };
    let cut_root = merkle_root_from_path(new_head.hash(), slot, &own_sibs);
    let pre_state_digest = nft_state_digest(&pre_root, pre_next);
    let post_state_digest = nft_state_digest(&post_root, post_next);
    let insert = BatchInsertWitness {
        statement: BatchInsertStatement {
            depth,
            pre_state_digest,
            post_state_digest,
            nullifiers: vec![x],
        },
        pre_root,
        post_root,
        pre_next_free_idx: pre_next,
        post_next_free_idx: post_next,
        runs: vec![GapRun { slot, pre_leaf, nullifiers: vec![x] }],
        updates: vec![
            SlotUpdateWitness {
                idx: slot,
                old_leaf: pre_leaf,
                new_leaf: new_head,
                siblings: own_sibs,
                old_root: pre_root,
                new_root: cut_root,
            },
            SlotUpdateWitness {
                idx: pre_next,
                old_leaf: GapLeaf::EMPTY,
                new_leaf: new_tail,
                siblings: next_sibs,
                old_root: cut_root,
                new_root: post_root,
            },
        ],
    };
    Some(GlobalSpend { nk, insert })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_sheetpan::sorted_gap_nft::SortedGapTree;

    fn nk(i: u64) -> [u8; 32] {
        let mut k = [0u8; 32];
        k[..8].copy_from_slice(&i.to_le_bytes());
        k[31] = 0x5A;
        k
    }

    #[test]
    fn global_nullifier_is_strictly_bounded_in_little_endian_order() {
        // Verify MSB is byte 49 (so clamping out[49] into 1..=254 forces KEY_MIN < x < KEY_MAX).
        let mut a = [0xFFu8; 50];
        a[49] = 1;
        let mut b = [0x00u8; 50];
        b[49] = 2;
        assert_eq!(cmp_digest50(&a, &b), Ordering::Less, "byte 49 must be the most-significant byte");

        for i in 0u64..1024 {
            let x = global_nullifier(&nk(i));
            assert!((1..=254).contains(&x[49]));
            assert_eq!(cmp_digest50(&KEY_MIN, &x), Ordering::Less);
            assert_eq!(cmp_digest50(&x, &KEY_MAX), Ordering::Less);
        }
    }

    #[test]
    fn persistent_archive_matches_sorted_gap_tree_and_shares_subtrees() {
        let mut v = GlobalVerifier::with_bounds(2, 5);
        let mut a = GlobalArchive::with_bounds(2, 5);
        let mut ref_tree = SortedGapTree::new(2).unwrap();
        let mut sync = GlobalSync::starting_with_bounds(2, 5, 0);
        assert_eq!(v.commitment(), a.commitment());
        assert_eq!(a.root(), ref_tree.root());

        // 31 nullifiers fill depths 2, 3, 4 and reach full capacity 32 at depth 5.
        let mut open_bucket: Vec<[u8; 32]> = Vec::new();
        for i in 0u64..31 {
            let k = nk(i);
            let old_archive = a.clone();
            let spend = a.insert(&k).unwrap();

            // Cross-check bit-for-bit against dsig_sheetpan::SortedGapTree.
            if ref_tree.next_free_idx() == ref_tree.capacity() {
                ref_tree.grow().unwrap();
            }
            let ref_w = ref_tree.apply_batch(&[global_nullifier(&k)]).unwrap();
            assert_eq!(spend.insert, ref_w, "persistent witness must match SortedGapTree at i={i}");
            assert_eq!(a.root(), ref_tree.root());
            assert_eq!(old_archive.next(), i + 1, "old snapshot must stay immutable");

            let raw = global_spend_to_bytes(&spend);
            let decoded = global_spend_from_bytes(&raw).expect("round-trip decode");
            assert_eq!(decoded, spend);
            v.spend(&decoded).unwrap();
            assert_eq!(v.commitment(), a.commitment());
            assert_eq!(v.depth(), a.depth());
            assert_eq!(v.next(), i + 2);

            // Sync with 1,000 empty quiet epochs in between spends: `buckets[0]` carries the
            // closing open epoch from the previous sync (`open_bucket`), followed by 1,000 empty
            // quiet epochs, then the new open epoch `[k]`.
            let mut buckets = Vec::with_capacity(1_002);
            buckets.push(open_bucket);
            buckets.extend(std::iter::repeat_with(Vec::new).take(1_000));
            buckets.push(vec![k]);
            sync.absorb(&buckets, &v.commitment()).unwrap();
            open_bucket = vec![k];
            assert!(!sync.has_history_for_key(&k));
            assert!(sync.history(&k).is_none());
        }
        assert_eq!(v.depth(), 5);
        assert_eq!(v.next(), 32);

        // Next insert at max_depth=5 refuses with Full without mutating state.
        let before = v.clone();
        assert_eq!(a.insert(&nk(999)), Err(Refusal::Full));
        let mut fake = global_spend_from_bytes(&global_spend_to_bytes(
            &GlobalArchive::with_bounds(2, 6).insert(&nk(999)).unwrap(),
        ))
        .unwrap();
        fake.nk = nk(999);
        assert_eq!(v.spend(&fake), Err(Refusal::Full));
        assert_eq!(v, before);

        // Frozen-vault openings accept every unspent probe and reject every spent nullifier
        // as well as out-of-range `idx >= next`.
        for i in 0u64..31 {
            assert!(a.open(&nk(i)).is_none());
            let fresh_open = a.open(&nk(10_000 + i)).unwrap();
            assert_eq!(v.accept_opened(&nk(10_000 + i), &fresh_open), Ok(()));
            assert_eq!(v.accept_opened(&nk(i), &fresh_open), Err(Refusal::Opening));
        }
        let v_small = GlobalVerifier::with_bounds(2, 4);
        let mut bad_idx = GlobalArchive::with_bounds(2, 4).open(&nk(1)).unwrap();
        bad_idx.idx = v_small.next(); // == 1, out of live range [0, next)
        assert_eq!(v_small.accept_opened(&nk(1), &bad_idx), Err(Refusal::Opening));

        // Planted defect: a state grown wrongly with hash_node(root, root) instead of
        // hash_node(root, empty[d]) refuses the honest post-growth insertion witness.
        let mut honest_a = GlobalArchive::with_bounds(2, 4);
        let mut honest_v = GlobalVerifier::with_bounds(2, 4);
        for i in 0..3u64 {
            let s = honest_a.insert(&nk(500 + i)).unwrap();
            honest_v.spend(&s).unwrap();
        }
        assert_eq!((honest_v.depth(), honest_v.next()), (2, 4));
        let pre_root = *honest_v.root();
        let bad_grown_root = hash_node(&pre_root, &pre_root);
        let mut bad_v = GlobalVerifier::from_bytes_with_bounds(
            &[&3u64.to_le_bytes()[..], &bad_grown_root, &4u64.to_le_bytes()].concat(),
            2,
            4,
        )
        .unwrap();
        let honest_grow_spend = honest_a.insert(&nk(503)).unwrap();
        assert_eq!(bad_v.spend(&honest_grow_spend), Err(Refusal::Insert));
        honest_v.spend(&honest_grow_spend).unwrap();
        assert_eq!((honest_v.depth(), honest_v.commitment()), (3, honest_a.commitment()));
    }

    #[test]
    fn duplicate_in_same_batch_and_wrong_serialization_are_refused() {
        let mut v = GlobalVerifier::with_bounds(2, 4);
        let mut a = GlobalArchive::with_bounds(2, 4);
        let s1 = a.insert(&nk(42)).unwrap();
        v.spend(&s1).unwrap();
        assert_eq!(v.spend(&s1), Err(Refusal::Insert));
        assert_eq!(a.insert(&nk(42)), Err(Refusal::Insert));

        let vb = v.to_bytes();
        assert_eq!(vb.len(), 66);
        assert_eq!(GlobalVerifier::from_bytes_with_bounds(&vb, 2, 4), Some(v.clone()));
        assert!(GlobalVerifier::from_bytes_with_bounds(&vb[..65], 2, 4).is_none());

        let mut bad_depth = vb.clone();
        bad_depth[0..8].copy_from_slice(&1u64.to_le_bytes());
        assert!(GlobalVerifier::from_bytes_with_bounds(&bad_depth, 2, 4).is_none());
        let mut bad_next = vb.clone();
        bad_next[58..66].copy_from_slice(&0u64.to_le_bytes());
        assert!(GlobalVerifier::from_bytes_with_bounds(&bad_next, 2, 4).is_none());
        let mut over_next = vb.clone();
        over_next[58..66].copy_from_slice(&5u64.to_le_bytes());
        assert!(GlobalVerifier::from_bytes_with_bounds(&over_next, 2, 4).is_none());
        // Invalid explicit bounds (start_depth == 0 or max_depth > MAX_DEPTH, e.g. depth = 64)
        // must return None without shift-overflow panic.
        assert!(GlobalVerifier::from_bytes_with_bounds(&vb, 0, 16).is_none());
        let mut depth64 = vb.clone();
        depth64[0..8].copy_from_slice(&64u64.to_le_bytes());
        assert!(GlobalVerifier::from_bytes_with_bounds(&depth64, 1, 64).is_none());
    }

    #[test]
    fn persistent_copy_shares_untouched_subtrees_on_large_tree() {
        // Populate 8,192 live leaves (4 full 2,048-leaf Merkle subtrees at height 11).
        let base = GlobalArchive::from_count_for_test(16, MAX_DEPTH, 8_192);
        let mut next = base.clone();
        let spend = next.insert(&nk(77_777)).unwrap();
        let mut v = GlobalVerifier::from_bytes(&[
            &16u64.to_le_bytes()[..],
            &base.root(),
            &8_192u64.to_le_bytes(),
        ].concat()).unwrap();
        v.spend(&spend).unwrap();
        assert_eq!(v.commitment(), next.commitment());

        // Helper: descend along a bit prefix (MSB first) to a populated Merkle subtree.
        fn subtree<'a>(mut cur: Option<&'a Arc<MerkleNode>>, steps: &[bool]) -> &'a Arc<MerkleNode> {
            for &go_right in steps {
                match cur.map(Arc::as_ref) {
                    Some(MerkleNode::Branch { left, right, .. }) => {
                        cur = if go_right { right.as_ref() } else { left.as_ref() };
                    }
                    _ => panic!("expected populated Merkle branch"),
                }
            }
            cur.expect("expected populated subtree")
        }
        // Roots differ because a new spend was recorded...
        assert!(!Arc::ptr_eq(base.merkle.as_ref().unwrap(), next.merkle.as_ref().unwrap()));
        // ...and at height 11 (5 steps down: 0,0,0,b1,b0 covering 4 chunks of 2,048 leaves in 0..8192),
        // `insert` modifies at most 1 chunk in 0..8192 (the append lands at 8192 = chunk 4), so at
        // least 3 of the 4 populated 2,048-leaf Merkle subtrees MUST be shared by exact Arc::ptr_eq!
        let mut shared_merkle_chunks = 0usize;
        for chunk in 0..4u8 {
            let path = [false, false, false, (chunk & 2) != 0, (chunk & 1) != 0];
            if Arc::ptr_eq(subtree(base.merkle.as_ref(), &path), subtree(next.merkle.as_ref(), &path)) {
                shared_merkle_chunks += 1;
            }
        }
        assert!(shared_merkle_chunks >= 3, "expected >=3 untouched 2,048-leaf Merkle subtrees shared via Arc::ptr_eq, got {shared_merkle_chunks}");

        // Likewise, in the persistent AVL gap index, collect all depth-3 subtrees of `base` and
        // confirm untouched distant AVL subtrees remain shared by exact Arc::ptr_eq in `next`.
        fn collect_avl_depth(node: Option<&Arc<GapNode>>, d: usize, out: &mut Vec<*const GapNode>) {
            let Some(n) = node else { return };
            if d == 0 {
                out.push(Arc::as_ptr(n));
                return;
            }
            collect_avl_depth(n.left.as_ref(), d - 1, out);
            collect_avl_depth(n.right.as_ref(), d - 1, out);
        }
        let (mut base_avl, mut next_avl) = (Vec::new(), Vec::new());
        collect_avl_depth(base.gaps.as_ref(), 3, &mut base_avl);
        collect_avl_depth(next.gaps.as_ref(), 3, &mut next_avl);
        let shared_avl = base_avl.iter().filter(|p| next_avl.contains(p)).count();
        assert!(shared_avl >= 4, "expected untouched AVL subtrees shared via Arc::ptr_eq, got {shared_avl}/{}", base_avl.len());
        assert_eq!(base.next(), 8_192);
        assert_eq!(next.next(), 8_193);

        // Growth-boundary immutability: holding a depth-2 full snapshot while the clone grows to
        // depth 3 keeps the old snapshot's root and depth-2 openings valid.
        let mut grow_base = GlobalArchive::with_bounds(2, 5);
        for i in 0..3u64 {
            grow_base.insert(&nk(10_000 + i)).unwrap();
        }
        assert_eq!((grow_base.depth(), grow_base.next()), (2, 4));
        let old_root = grow_base.root();
        let mut grown = grow_base.clone();
        grown.insert(&nk(10_003)).unwrap();
        assert_eq!((grow_base.depth(), grow_base.next(), grow_base.root()), (2, 4, old_root));
        assert_eq!((grown.depth(), grown.next()), (3, 5));
        let probe = nk(999_999);
        let old_open = grow_base.open(&probe).unwrap();
        let new_open = grown.open(&probe).unwrap();
        assert_eq!(old_open.siblings.len(), 2);
        assert_eq!(new_open.siblings.len(), 3);
        assert!(old_open.check(2, &old_root, &global_nullifier(&probe)));
        assert!(new_open.check(3, &grown.root(), &global_nullifier(&probe)));
    }

    /// Kills N36 (`run.slot >= next`), N37 (`EMPTY` append-slot Merkle check against `cut` — S0 root hijack!),
    /// and N38 (`o.idx < self.next` even when an unallocated slot carries a non-empty synthetic leaf).
    #[test]
    fn verify_single_insert_and_opened_reject_forged_append_root_hijack_and_unallocated_slot() {
        // 1. Positive control + N37 killer (S0 arbitrary Merkle root hijack / infinite double-spend):
        let mut a = GlobalArchive::new();
        let v = a.verifier();
        let good = a.insert(&nk(1234)).unwrap();
        let mut v_ok = v.clone();
        v_ok.spend(&good).expect("honest spend witness must succeed");

        // Corrupt a single sibling in `append.siblings`: without the EMPTY-leaf check at `next`
        // against `cut` (N37), `verify_single_insert` accepts the forged append path and overwrites
        // the global nullifier root with an attacker-controlled tree!
        let mut hijacked = good.clone();
        hijacked.append.siblings[0][0] ^= 0x01;
        assert_eq!(
            v.clone().spend(&hijacked),
            Err(Refusal::Insert),
            "forged append sibling path MUST be rejected (N37 S0 root hijack)"
        );

        // 2. Kills N36 (`run.slot >= next`) directly even if a synthetic non-empty leaf sits at slot >= next:
        let depth = START_DEPTH;
        let x = global_nullifier(&nk(9999));
        let synthetic_gap = GapLeaf { lo: KEY_MIN, hi: KEY_MAX };
        let zero_sibs = vec![[0u8; 50]; depth];
        // Build a tree with `synthetic_gap` at unallocated slot 2 (while next == 1) and EMPTY at slot 1!
        let mut leaves_root = synthetic_gap.hash();
        // Construct an explicit 2-leaf subtree at indices (0,1,2,3) with EMPTY at 1 and synthetic_gap at 2:
        let empty_h = GapLeaf::EMPTY.hash();
        let pair01 = hash_node(&empty_h, &empty_h);
        let pair23 = hash_node(&leaves_root, &empty_h);
        let mut root_bad = hash_node(&pair01, &pair23);
        let mut run_sibs = vec![empty_h, pair01];
        let mut app_sibs = vec![empty_h, hash_node(&GapLeaf { lo: KEY_MIN, hi: x }.hash(), &empty_h)];
        let mut cur_e = hash_node(&empty_h, &empty_h);
        cur_e = hash_node(&cur_e, &cur_e);
        for _ in 2..depth {
            root_bad = hash_node(&root_bad, &cur_e);
            run_sibs.push(cur_e);
            app_sibs.push(cur_e);
            cur_e = hash_node(&cur_e, &cur_e);
        }
        let bad_run = GapRun { slot: 2, lo: KEY_MIN, hi: KEY_MAX, siblings: run_sibs };
        let bad_app = AppendProof { siblings: app_sibs };
        assert!(
            verify_single_insert(depth, root_bad, 1, x, &bad_run, &bad_app).is_none(),
            "slot >= next MUST be rejected even when both cut and append Merkle paths match (N36)"
        );

        // 3. Kills N38 (`o.idx < self.next` in GlobalVerifier::accept_opened) with a synthetic non-empty leaf at idx == next:
        leaves_root = merkle_root_from_path(synthetic_gap.hash(), 1, &zero_sibs);
        let v_unalloc = GlobalVerifier::from_bytes_with_bounds(
            &[&(depth as u64).to_le_bytes()[..], &leaves_root, &1u64.to_le_bytes()].concat(),
            START_DEPTH,
            MAX_DEPTH,
        )
        .unwrap();
        let forged_open = Opening { idx: 1, lo: KEY_MIN, hi: KEY_MAX, siblings: zero_sibs };
        assert!(forged_open.check(depth, &leaves_root, &x), "opening itself passes Merkle+gap check");
        assert_eq!(
            v_unalloc.accept_opened(&nk(9999), &forged_open),
            Err(Refusal::Opening),
            "accept_opened MUST reject idx >= next even when Opening::check passes (N38)"
        );
    }

}

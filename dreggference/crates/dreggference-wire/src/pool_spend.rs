// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The `DRGPOOL4` note, its 4-ary `TurboSHAKE256` pool tree, and the witness of the zero-knowledge
//! pool-spend circuit `PanZk.Authmesh.PoolSpend.poolSpendCircuit`.
//!
//! **Note.** A depositor samples a 32-byte `seed` and a 32-byte `salt` and takes 64 bytes of
//! `TurboSHAKE256("DRGPOOL4/NOTE/v1" || seed || salt)` (12 rounds, domain byte `0x1F`): bytes
//! `0..32` are the pool leaf it deposits, bytes `32..64` the nullifier it reveals when it spends.
//!
//! **Tree.** Depth [`POOL_QUAD_DEPTH`] `= 10`, arity 4 (`4^10 = 2^20` leaves). A node is the first
//! 32 bytes of `TurboSHAKE256("DRGPQN1" || c0 || c1 || c2 || c3)`: `135` bytes, the largest message
//! one rate block holds, so every hash in the tree and in the circuit is one permutation. An
//! empty leaf is 32 zero bytes.
//!
//! **Circuit.** `3,795` words, `3,793` rows: one note hash and ten node hashes. Its 12 public
//! words are the pool root, the nullifier and the claim binding
//! ([`crate::anon_pool::PoolOpenClaim::spend_public_words`]). [`pool_spend_witness`] lays out the
//! word trace in the circuit's order; [`POOL_SPEND_VK_DIGEST`] pins the circuit bytes.

#[cfg(feature = "alloc")]
use alloc::collections::BTreeMap;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use dsig_field::keccak::{keccak_p12, State};

/// Message prefix of the note hash.
pub const POOL_NOTE_TAG: &[u8; 16] = b"DRGPOOL4/NOTE/v1";
/// Message prefix of a tree node hash.
pub const POOL_NODE_TAG: &[u8; 7] = b"DRGPQN1";
/// `TurboSHAKE256` domain separation byte of both hashes.
pub const POOL_HASH_DOMAIN: u8 = 0x1F;
/// Levels of the 4-ary pool tree.
pub const POOL_QUAD_DEPTH: usize = 10;

/// Witness words of the pool-spend circuit.
pub const POOL_SPEND_WORDS: usize = 3_795;
/// `WordAndRow`s of the pool-spend circuit.
pub const POOL_SPEND_ROWS: usize = 3_793;
/// Scratch bytes the verifier appends to a proof stage of this circuit after the proof:
/// one entry per live row and word and `1,536` weight buckets of 24 bytes each.
pub const POOL_SPEND_STAGE_TAIL_BYTES: usize = (POOL_SPEND_WORDS + POOL_SPEND_ROWS + 1_536) * 24;
/// The verifier's digest of the pool-spend verifying key: `keccak256` of
/// [`pool_spend_vk_payload`] over the Lean-emitted circuit bytes (`artifacts/pool_spend_q10.wprg`).
/// A pool vault pins this value as its spend gate.
pub const POOL_SPEND_VK_DIGEST: [u8; 32] = [
    0xc7, 0x80, 0x93, 0x4d, 0x8d, 0xd0, 0xcc, 0x93, 0x31, 0x78, 0xd1, 0x6e, 0x6a, 0x48, 0x7f, 0xc7,
    0x5e, 0x39, 0xf8, 0x2d, 0x29, 0xd8, 0x36, 0x3d, 0x05, 0x29, 0x8a, 0x8f, 0x17, 0x42, 0x85, 0x8d,
];

/// Roots of the empty 4-ary subtrees: `zeros[0] = [0; 32]`,
/// `zeros[l + 1] = quad_node_hash(&[zeros[l]; 4])`.
pub const POOL_QUAD_ZERO_HASHES: [[u8; 32]; POOL_QUAD_DEPTH + 1] = [
    [0; 32],
    [
        0x3f, 0x41, 0x0f, 0x43, 0xbb, 0x33, 0xb7, 0x82, 0xb0, 0x01, 0x21, 0x47, 0xde, 0x48, 0x6f,
        0xf7, 0x94, 0x7c, 0xcc, 0x2e, 0xe3, 0xe4, 0x5a, 0xc1, 0x52, 0x4f, 0x9f, 0x9b, 0x77, 0x9f,
        0x74, 0x15,
    ],
    [
        0xd1, 0x7d, 0xae, 0x72, 0x18, 0xac, 0x36, 0xc0, 0x91, 0x80, 0xef, 0xb6, 0x39, 0xa1, 0x80,
        0x1c, 0xb5, 0xc2, 0xe6, 0x09, 0x4c, 0x3a, 0x57, 0x34, 0x9b, 0xc0, 0xec, 0x3f, 0x19, 0x98,
        0x20, 0x69,
    ],
    [
        0x8b, 0x2c, 0x84, 0x49, 0xb1, 0xa5, 0x4a, 0x3e, 0x33, 0xe2, 0xca, 0x03, 0x2c, 0xd3, 0xf6,
        0xef, 0x6c, 0xdf, 0x2e, 0x1b, 0xec, 0x21, 0x3b, 0x68, 0xe0, 0xe4, 0x01, 0xa8, 0x36, 0xca,
        0xb6, 0xc6,
    ],
    [
        0x97, 0x5f, 0x9c, 0x22, 0xf9, 0xb8, 0x49, 0x78, 0x37, 0x1c, 0x7b, 0x01, 0x16, 0xd9, 0xbb,
        0x23, 0xc2, 0x3e, 0x9e, 0x66, 0x9e, 0xee, 0x1f, 0x1b, 0xbc, 0x41, 0xe4, 0xc0, 0x1f, 0x12,
        0x6a, 0x95,
    ],
    [
        0x91, 0xb0, 0xb2, 0xe9, 0x59, 0x37, 0xe8, 0x08, 0xd2, 0xb7, 0x02, 0x98, 0x86, 0x9e, 0xf6,
        0xfb, 0x6f, 0xf0, 0xe7, 0x3f, 0x9f, 0xe3, 0x97, 0x40, 0x08, 0xb3, 0x1e, 0xc2, 0xec, 0x3a,
        0x3b, 0x7d,
    ],
    [
        0xd3, 0x63, 0xee, 0x9c, 0x86, 0x0a, 0x02, 0xd7, 0xc6, 0x85, 0x34, 0x98, 0x62, 0xec, 0xe3,
        0x55, 0x21, 0x40, 0xe4, 0xc7, 0x0e, 0x48, 0x8b, 0x62, 0x63, 0xfc, 0x6d, 0x61, 0x86, 0xc2,
        0x4a, 0x4d,
    ],
    [
        0x4a, 0x3a, 0x28, 0x02, 0xb0, 0xbf, 0x65, 0x9b, 0x21, 0x53, 0x5d, 0xd9, 0x67, 0x29, 0x63,
        0x53, 0x72, 0xad, 0x11, 0xcd, 0x2b, 0x9a, 0x7a, 0x16, 0x88, 0xfc, 0xaa, 0xaf, 0x77, 0x17,
        0xd4, 0x04,
    ],
    [
        0x8d, 0x93, 0xd5, 0x08, 0x0c, 0xd1, 0x57, 0xd2, 0x89, 0xa7, 0xd1, 0x59, 0x12, 0x4a, 0xe1,
        0x00, 0x0d, 0xc4, 0x83, 0x55, 0xb1, 0xec, 0x60, 0x77, 0x5b, 0xb2, 0x94, 0x47, 0x1c, 0x17,
        0xc1, 0xef,
    ],
    [
        0x43, 0x7d, 0xba, 0x4b, 0x7a, 0xbc, 0xce, 0x90, 0x35, 0xe2, 0x21, 0xb1, 0x99, 0x68, 0x9e,
        0x4b, 0x9b, 0x6d, 0xaf, 0x4c, 0x33, 0x2e, 0x00, 0x79, 0x87, 0x60, 0x88, 0xee, 0x72, 0x38,
        0x17, 0xe9,
    ],
    [
        0x97, 0xb9, 0x4a, 0xeb, 0xeb, 0x94, 0xb0, 0x2b, 0x4f, 0x51, 0xdb, 0x7b, 0xfe, 0x88, 0x87,
        0x9d, 0x7b, 0x56, 0x89, 0x91, 0x81, 0x87, 0x7b, 0x80, 0x46, 0x47, 0x15, 0x35, 0xad, 0xaa,
        0x11, 0x15,
    ],
];

/// The 25 limbs of the single padded `TurboSHAKE256` rate block of `tag || body`
/// (`tag.len() + body.len() <= 135`).
fn absorb_block(tag: &[u8], body: &[u8]) -> State {
    let len = tag.len() + body.len();
    assert!(len <= 135);
    let mut blk = [0u8; 200];
    blk[..tag.len()].copy_from_slice(tag);
    blk[tag.len()..len].copy_from_slice(body);
    blk[len] ^= POOL_HASH_DOMAIN;
    blk[135] ^= 0x80;
    let mut st: State = [0u64; 25];
    for (limb, chunk) in st.iter_mut().zip(blk.chunks_exact(8)) {
        *limb = u64::from_le_bytes(chunk.try_into().expect("8"));
    }
    st
}

fn limbs_to_32(st: &State, first: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&st[first + i].to_le_bytes());
    }
    out
}

/// A pool note: the leaf deposited into the pool and the nullifier revealed by its spend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolNote {
    pub leaf: [u8; 32],
    pub nullifier: [u8; 32],
}

/// The note of `(seed, salt)`.
pub fn pool_note(seed: &[u8; 32], salt: &[u8; 32]) -> PoolNote {
    let mut body = [0u8; 64];
    body[..32].copy_from_slice(seed);
    body[32..].copy_from_slice(salt);
    let mut st = absorb_block(POOL_NOTE_TAG, &body);
    keccak_p12(&mut st);
    PoolNote { leaf: limbs_to_32(&st, 0), nullifier: limbs_to_32(&st, 4) }
}

/// The tree node over four children, in order.
pub fn quad_node_hash(children: &[[u8; 32]; 4]) -> [u8; 32] {
    let mut body = [0u8; 128];
    for (dst, c) in body.chunks_exact_mut(32).zip(children) {
        dst.copy_from_slice(c);
    }
    let mut st = absorb_block(POOL_NODE_TAG, &body);
    keccak_p12(&mut st);
    limbs_to_32(&st, 0)
}

/// One level of a 4-ary authentication path: the position (`0..4`) of the running node among its
/// parent's children, and the other three children in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadStep {
    pub position: u8,
    pub siblings: [[u8; 32]; 3],
}

impl QuadStep {
    /// The parent's four children with `cur` at [`Self::position`].
    pub fn children(&self, cur: &[u8; 32]) -> [[u8; 32]; 4] {
        let p = usize::from(self.position & 3);
        let mut out = [[0u8; 32]; 4];
        let mut s = 0usize;
        for (i, slot) in out.iter_mut().enumerate() {
            if i == p {
                *slot = *cur;
            } else {
                *slot = self.siblings[s];
                s += 1;
            }
        }
        out
    }
}

/// The root a leaf-to-root `path` reaches from `leaf`.
pub fn quad_path_root(leaf: &[u8; 32], path: &[QuadStep]) -> [u8; 32] {
    let mut cur = *leaf;
    for step in path {
        cur = quad_node_hash(&step.children(&cur));
    }
    cur
}

/// Sparse mirror of a 4-ary pool tree: the same roots as the on-chain pool, and authentication
/// paths against the tree as it stood after any earlier number of deposits.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct SparseQuadPoolTree {
    depth: usize,
    next_leaf_index: u32,
    /// Non-empty nodes keyed by `(level, index)`; level `0` is the leaf row.
    nodes: BTreeMap<(usize, u32), [u8; 32]>,
}

#[cfg(feature = "alloc")]
impl SparseQuadPoolTree {
    /// An empty tree of `depth` levels (`1..=POOL_QUAD_DEPTH`).
    pub fn new(depth: usize) -> Option<Self> {
        if depth == 0 || depth > POOL_QUAD_DEPTH {
            return None;
        }
        Some(Self { depth, next_leaf_index: 0, nodes: BTreeMap::new() })
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn len(&self) -> u32 {
        self.next_leaf_index
    }

    pub fn is_empty(&self) -> bool {
        self.next_leaf_index == 0
    }

    fn node(&self, level: usize, index: u32) -> [u8; 32] {
        self.nodes.get(&(level, index)).copied().unwrap_or(POOL_QUAD_ZERO_HASHES[level])
    }

    pub fn root(&self) -> [u8; 32] {
        self.node(self.depth, 0)
    }

    /// Append one non-zero leaf, returning `(leaf_index, new_root)`; `None` if the leaf is zero
    /// or the tree is full.
    pub fn insert(&mut self, leaf: [u8; 32]) -> Option<(u32, [u8; 32])> {
        if leaf == [0u8; 32] || u64::from(self.next_leaf_index) >= 1u64 << (2 * self.depth) {
            return None;
        }
        let idx = self.next_leaf_index;
        self.next_leaf_index += 1;
        let mut pos = idx;
        let mut cur = leaf;
        self.nodes.insert((0, pos), cur);
        for lvl in 0..self.depth {
            let group = pos >> 2;
            let children = core::array::from_fn(|i| self.node(lvl, group * 4 + i as u32));
            cur = quad_node_hash(&children);
            pos = group;
            self.nodes.insert((lvl + 1, pos), cur);
        }
        Some((idx, cur))
    }

    /// Node `(level, index)` of the tree holding only the first `prefix_len` leaves.
    fn node_at_prefix(&self, prefix_len: u32, level: usize, index: u32) -> [u8; 32] {
        let p = u64::from(prefix_len);
        let start = u64::from(index) << (2 * level);
        if start >= p {
            return POOL_QUAD_ZERO_HASHES[level];
        }
        let end = (u64::from(index) + 1) << (2 * level);
        if end <= p {
            return self.node(level, index);
        }
        let children =
            core::array::from_fn(|i| self.node_at_prefix(prefix_len, level - 1, index * 4 + i as u32));
        quad_node_hash(&children)
    }

    /// The authentication path of leaf `index` in the tree holding the first `prefix_len` leaves
    /// (`index < prefix_len <= self.len()`), and that tree's root: the path to prove against a
    /// pool checkpoint root after later deposits have landed.
    pub fn opening_at(&self, index: u32, prefix_len: u32) -> Option<(Vec<QuadStep>, [u8; 32])> {
        if prefix_len > self.next_leaf_index || index >= prefix_len {
            return None;
        }
        let mut path = Vec::with_capacity(self.depth);
        let mut pos = index;
        for lvl in 0..self.depth {
            let group = pos >> 2;
            let position = (pos & 3) as u8;
            let mut siblings = [[0u8; 32]; 3];
            let mut s = 0usize;
            for i in 0..4u32 {
                if i != u32::from(position) {
                    siblings[s] = self.node_at_prefix(prefix_len, lvl, group * 4 + i);
                    s += 1;
                }
            }
            path.push(QuadStep { position, siblings });
            pos = group;
        }
        Some((path, self.node_at_prefix(prefix_len, self.depth, 0)))
    }

    /// [`Self::opening_at`] against the current tree.
    pub fn opening(&self, index: u32) -> Option<(Vec<QuadStep>, [u8; 32])> {
        self.opening_at(index, self.next_leaf_index)
    }
}

/// The verifier's verifying-key payload for circuit bytes `wprg` with no lookup table:
/// `wprg.len() as u32 LE || wprg || [0; 4]`.
#[cfg(feature = "alloc")]
pub fn pool_spend_vk_payload(wprg: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + wprg.len());
    out.extend_from_slice(&(wprg.len() as u32).to_le_bytes());
    out.extend_from_slice(wprg);
    out.extend_from_slice(&[0u8; 4]);
    out
}

#[cfg(feature = "alloc")]
mod witness {
    use super::*;
    use dsig_field::keccak::{round, RC12};

    /// First word of the note hash gadget.
    const NOTE_BASE: usize = 20;
    /// First word of level `0`, and words per level.
    const LEVELS_BASE: usize = 345;
    const LEVEL_WORDS: usize = 345;
    /// Offset of a level's node hash gadget.
    const NODE_OFF: usize = 20;

    /// Write the 13 states of one hash gadget at `words[base..base + 325]` and return the last.
    fn trace_hash(words: &mut [u64], base: usize, tag: &[u8], body: &[u8]) -> State {
        let mut st = absorb_block(tag, body);
        words[base..base + 25].copy_from_slice(&st);
        for (k, &rc) in RC12.iter().enumerate() {
            round(&mut st, rc);
            words[base + 25 * (k + 1)..base + 25 * (k + 2)].copy_from_slice(&st);
        }
        st
    }

    fn put32(words: &mut [u64], at: usize, v: &[u8; 32]) {
        for i in 0..4 {
            words[at + i] = u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().expect("8"));
        }
    }

    /// The pool-spend circuit's word trace for the note `(seed, salt)` opened along `path`
    /// (leaf to root), with claim binding `binding`.
    ///
    /// Words `0..4` are the root `path` reaches, `4..8` the note's nullifier, `8..12` `binding`.
    /// The trace satisfies the circuit for any `path` of [`POOL_QUAD_DEPTH`] steps; the proof is
    /// useful only if that root is one the pool holds.
    pub fn pool_spend_witness(
        seed: &[u8; 32],
        salt: &[u8; 32],
        path: &[QuadStep; POOL_QUAD_DEPTH],
        binding: &[u8; 32],
    ) -> Vec<u64> {
        let mut w = alloc::vec![0u64; POOL_SPEND_WORDS];
        put32(&mut w, 8, binding);
        put32(&mut w, 12, seed);
        put32(&mut w, 16, salt);

        let mut body = [0u8; 64];
        body[..32].copy_from_slice(seed);
        body[32..].copy_from_slice(salt);
        let st = trace_hash(&mut w, NOTE_BASE, POOL_NOTE_TAG, &body);
        let mut cur = limbs_to_32(&st, 0);
        put32(&mut w, 4, &limbs_to_32(&st, 4));

        for (t, step) in path.iter().enumerate() {
            let base = LEVELS_BASE + LEVEL_WORDS * t;
            let children = step.children(&cur);
            w[base + usize::from(step.position & 3)] = u64::MAX;
            let mut body = [0u8; 128];
            for (p, c) in children.iter().enumerate() {
                put32(&mut w, base + 4 + 4 * p, c);
                body[32 * p..32 * p + 32].copy_from_slice(c);
            }
            let st = trace_hash(&mut w, base + NODE_OFF, POOL_NODE_TAG, &body);
            cur = limbs_to_32(&st, 0);
        }
        put32(&mut w, 0, &cur);
        w
    }
}

#[cfg(feature = "alloc")]
pub use witness::pool_spend_witness;

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::turboshake256;

    #[test]
    fn note_and_node_are_one_block_turboshake256() {
        let seed: [u8; 32] = core::array::from_fn(|i| i as u8);
        let salt: [u8; 32] = core::array::from_fn(|i| 32 + i as u8);
        let mut msg = [0u8; 80];
        msg[..16].copy_from_slice(POOL_NOTE_TAG);
        msg[16..48].copy_from_slice(&seed);
        msg[48..].copy_from_slice(&salt);
        let mut out = [0u8; 64];
        turboshake256(&msg, POOL_HASH_DOMAIN, &mut out);
        let note = pool_note(&seed, &salt);
        assert_eq!(note.leaf, out[..32]);
        assert_eq!(note.nullifier, out[32..]);
        // Independent reference value for this input.
        assert_eq!(
            note.leaf,
            [
                0x83, 0x8d, 0x23, 0xc3, 0x60, 0x8b, 0xcb, 0x18, 0x4e, 0x4c, 0x47, 0x2c, 0xf2, 0x69,
                0x70, 0x0e, 0x34, 0x97, 0xbd, 0xe0, 0x2e, 0x02, 0x59, 0x2c, 0x0b, 0xab, 0xb8, 0xc9,
                0x95, 0x1b, 0x45, 0x7b
            ]
        );

        let children: [[u8; 32]; 4] = core::array::from_fn(|c| [c as u8 + 1; 32]);
        let mut msg = [0u8; 135];
        msg[..7].copy_from_slice(POOL_NODE_TAG);
        for (c, child) in children.iter().enumerate() {
            msg[7 + 32 * c..39 + 32 * c].copy_from_slice(child);
        }
        let mut out = [0u8; 32];
        turboshake256(&msg, POOL_HASH_DOMAIN, &mut out);
        assert_eq!(quad_node_hash(&children), out);
    }

    #[test]
    fn zero_hashes_are_the_empty_subtree_roots() {
        assert_eq!(POOL_QUAD_ZERO_HASHES[0], [0u8; 32]);
        for l in 0..POOL_QUAD_DEPTH {
            assert_eq!(
                POOL_QUAD_ZERO_HASHES[l + 1],
                quad_node_hash(&[POOL_QUAD_ZERO_HASHES[l]; 4]),
                "level {l}"
            );
        }
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn sparse_tree_paths_reach_current_and_historical_roots() {
        let mut tree = SparseQuadPoolTree::new(POOL_QUAD_DEPTH).unwrap();
        assert_eq!(tree.root(), POOL_QUAD_ZERO_HASHES[POOL_QUAD_DEPTH]);
        assert!(tree.insert([0u8; 32]).is_none());
        let mut roots = alloc::vec![tree.root()];
        let leaves: Vec<[u8; 32]> = (0..23u8).map(|i| [i + 1; 32]).collect();
        for leaf in &leaves {
            let (_, root) = tree.insert(*leaf).unwrap();
            roots.push(root);
        }
        for (i, leaf) in leaves.iter().enumerate() {
            for prefix in (i + 1)..=leaves.len() {
                let (path, root) = tree.opening_at(i as u32, prefix as u32).unwrap();
                assert_eq!(root, roots[prefix]);
                assert_eq!(path.len(), POOL_QUAD_DEPTH);
                assert_eq!(quad_path_root(leaf, &path), root, "leaf {i} prefix {prefix}");
                assert_eq!(u32::from(path[0].position), i as u32 & 3);
            }
        }
        assert!(tree.opening_at(5, 5).is_none());
        assert!(tree.opening_at(0, 24).is_none());
        // A different leaf does not reach the root along another leaf's path.
        let (path, root) = tree.opening(7).unwrap();
        assert_ne!(quad_path_root(&leaves[8], &path), root);
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn witness_carries_the_note_the_path_root_and_the_binding() {
        let seed = [0x11u8; 32];
        let salt = [0x22u8; 32];
        let note = pool_note(&seed, &salt);
        let mut tree = SparseQuadPoolTree::new(POOL_QUAD_DEPTH).unwrap();
        for i in 0..6u8 {
            tree.insert([i + 9; 32]).unwrap();
        }
        let (idx, root) = tree.insert(note.leaf).unwrap();
        let (path, root_at) = tree.opening(idx).unwrap();
        assert_eq!(root, root_at);
        let path: [QuadStep; POOL_QUAD_DEPTH] = path.try_into().unwrap();
        let binding = [0x33u8; 32];
        let w = pool_spend_witness(&seed, &salt, &path, &binding);
        assert_eq!(w.len(), POOL_SPEND_WORDS);
        let word32 = |at: usize| -> [u8; 32] {
            let mut o = [0u8; 32];
            for i in 0..4 {
                o[8 * i..8 * i + 8].copy_from_slice(&w[at + i].to_le_bytes());
            }
            o
        };
        assert_eq!(word32(0), root);
        assert_eq!(word32(4), note.nullifier);
        assert_eq!(word32(8), binding);
        // The note gadget's last state holds the leaf, and the per-round trace agrees with the
        // library permutation.
        assert_eq!(word32(20 + 300), note.leaf);
        assert_eq!(word32(345 + 345 * 9 + 20 + 300), root);
        // Exactly one position mask per level.
        for t in 0..POOL_QUAD_DEPTH {
            let base = 345 + 345 * t;
            let masks = &w[base..base + 4];
            assert_eq!(masks.iter().filter(|&&m| m == u64::MAX).count(), 1);
            assert_eq!(masks.iter().filter(|&&m| m == 0).count(), 3);
        }
    }
}

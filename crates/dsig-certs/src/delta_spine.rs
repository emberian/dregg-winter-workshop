//! Incremental authenticated multiplicity spines (`Dsig.Incremental.DeltaLogUp`).
//!
//! The verifier holds a rolling Merkle root over a depth-`d` binary tree of `Fp61` counts. A
//! tick applies signed changes `(key, z)`; each change carries one row `(old, new, siblings)`
//! whose siblings authenticate `old` against the current root and `new` against the next one,
//! and `new = old + z` exactly over the integers (`checkRow`, `row_exact`). A tick costs
//! `O(|Δ| · d)` hashes regardless of the number of keys. Against an injective hash every
//! accepting tick yields a tree with exactly the updated counts (`deltaTick_ideal_sound`);
//! [`checkTick`](check_tick) mirrors the Lean checker and [`SpineTree::tick`] is its
//! completeness witness (`deltaTick_complete`).

use std::collections::HashMap;

use dsig_field::fp::P;
use dsig_field::keccak::{DIGEST_BYTES, turboshake256};

/// `Dsig.Incremental.Node`, with the hash left abstract (`Hash := Node → WideAnchor`).
pub trait SpineHash {
    type Anchor: Clone + Eq + core::fmt::Debug;
    fn leaf(&self, count: u64) -> Self::Anchor;
    fn fork(&self, left: &Self::Anchor, right: &Self::Anchor) -> Self::Anchor;
}

/// The production instance: domain-separated `TurboSHAKE256` with 50-byte anchors.
#[derive(Clone, Copy, Debug, Default)]
pub struct TurboShakeSpine;

/// TurboSHAKE256 domain byte of spine nodes (distinct from `dsig_field::keccak::DOMAINS` and `0x2A`).
pub const DOMAIN_SPINE: u8 = 0x2B;

impl SpineHash for TurboShakeSpine {
    type Anchor = [u8; DIGEST_BYTES];

    fn leaf(&self, count: u64) -> Self::Anchor {
        let mut msg = [0u8; 9];
        msg[1..].copy_from_slice(&count.to_le_bytes());
        let mut out = [0u8; DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_SPINE, &mut out);
        out
    }

    fn fork(&self, left: &Self::Anchor, right: &Self::Anchor) -> Self::Anchor {
        let mut msg = Vec::with_capacity(1 + 2 * DIGEST_BYTES);
        msg.push(1);
        msg.extend_from_slice(left);
        msg.extend_from_slice(right);
        let mut out = [0u8; DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_SPINE, &mut out);
        out
    }
}

/// `Key d`: `key[0]` is the branch taken at the root (`Spine.push` head).
pub type Key = Vec<bool>;

/// `Dsig.Incremental.Change`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub key: Key,
    pub amount: i128,
}

/// `Dsig.Incremental.Row`: `path[0]` is the sibling at the root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row<A> {
    pub old: u64,
    pub new: u64,
    pub path: Vec<A>,
}

/// Mirrors `Dsig.Incremental.ascend`.
pub fn ascend<H: SpineHash>(h: &H, n: u64, key: &[bool], path: &[H::Anchor]) -> Option<H::Anchor> {
    if key.len() != path.len() {
        return None;
    }
    let mut acc = h.leaf(n);
    for (b, sib) in key.iter().zip(path).rev() {
        acc = if *b { h.fork(sib, &acc) } else { h.fork(&acc, sib) };
    }
    Some(acc)
}

/// Mirrors `Dsig.Incremental.checkRow` (`old + z⁺ = new + z⁻`, both sides below `p61`).
pub fn check_row(old: u64, new: u64, z: i128) -> bool {
    if old >= P || new >= P {
        return false;
    }
    let (pos, neg) = (z.max(0), (-z).max(0));
    let l = old as i128 + pos;
    let r = new as i128 + neg;
    l < P as i128 && r < P as i128 && l == r
}

/// Mirrors `Dsig.Incremental.checkTick`.
pub fn check_tick<H: SpineHash>(h: &H, init_root: &H::Anchor, final_root: &H::Anchor, changes: &[Change], rows: &[Row<H::Anchor>]) -> bool {
    if changes.len() != rows.len() {
        return false;
    }
    let mut cur = init_root.clone();
    for (e, r) in changes.iter().zip(rows) {
        if ascend(h, r.old, &e.key, &r.path).as_ref() != Some(&cur) || !check_row(r.old, r.new, e.amount) {
            return false;
        }
        cur = ascend(h, r.new, &e.key, &r.path).expect("lengths checked");
    }
    cur == *final_root
}

/// A sparse depth-`d` tree of counts (absent keys count `0`), storing only non-default nodes.
pub struct SpineTree<H: SpineHash> {
    hash: H,
    depth: usize,
    /// `empty[l]`: root of an all-zero subtree of height `l`.
    empty: Vec<H::Anchor>,
    /// `(height, prefix bits) -> anchor` for non-empty subtrees.
    nodes: HashMap<(usize, Vec<bool>), H::Anchor>,
    counts: HashMap<Key, u64>,
}

impl<H: SpineHash> SpineTree<H> {
    pub fn new(hash: H, depth: usize) -> Self {
        let mut empty = vec![hash.leaf(0)];
        for l in 0..depth {
            let e = hash.fork(&empty[l], &empty[l]);
            empty.push(e);
        }
        Self { hash, depth, empty, nodes: HashMap::new(), counts: HashMap::new() }
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    fn node(&self, height: usize, prefix: &[bool]) -> H::Anchor {
        self.nodes.get(&(height, prefix.to_vec())).cloned().unwrap_or_else(|| self.empty[height].clone())
    }

    pub fn root(&self) -> H::Anchor {
        self.node(self.depth, &[])
    }

    /// `Dsig.Incremental.read`.
    pub fn read(&self, key: &[bool]) -> u64 {
        self.counts.get(key).copied().unwrap_or(0)
    }

    /// The private `siblings`.
    pub fn siblings(&self, key: &[bool]) -> Vec<H::Anchor> {
        (0..self.depth)
            .map(|i| {
                let mut p = key[..i].to_vec();
                p.push(!key[i]);
                self.node(self.depth - i - 1, &p)
            })
            .collect()
    }

    /// `Dsig.Incremental.write`.
    pub fn write(&mut self, key: &[bool], n: u64) {
        assert_eq!(key.len(), self.depth, "key depth");
        if n == 0 {
            self.counts.remove(key);
        } else {
            self.counts.insert(key.to_vec(), n);
        }
        let mut acc = self.hash.leaf(n);
        self.nodes.insert((0, key.to_vec()), acc.clone());
        for i in (0..self.depth).rev() {
            let mut sib = key[..i].to_vec();
            sib.push(!key[i]);
            let s = self.node(self.depth - i - 1, &sib);
            acc = if key[i] { self.hash.fork(&s, &acc) } else { self.hash.fork(&acc, &s) };
            self.nodes.insert((self.depth - i, key[..i].to_vec()), acc.clone());
        }
    }

    /// Apply `changes` in order, returning the rows `checkTick` needs, or `None` (with the tree
    /// unchanged) if some intermediate count would leave `[0, p61)` (`Updates` has no run).
    pub fn tick(&mut self, changes: &[Change]) -> Option<Vec<Row<H::Anchor>>> {
        let mut staged: HashMap<Key, u64> = HashMap::new();
        for e in changes {
            if e.key.len() != self.depth {
                return None;
            }
            let old = staged.get(&e.key).copied().unwrap_or_else(|| self.read(&e.key));
            let new = old as i128 + e.amount;
            if !(0..P as i128).contains(&new) {
                return None;
            }
            staged.insert(e.key.clone(), new as u64);
        }
        let mut rows = Vec::with_capacity(changes.len());
        for e in changes {
            let old = self.read(&e.key);
            let new = (old as i128 + e.amount) as u64;
            rows.push(Row { old, new, path: self.siblings(&e.key) });
            self.write(&e.key, new);
        }
        Some(rows)
    }
}

/// The big-endian bits of `k` as a depth-`d` key.
pub fn key_of(k: u64, depth: usize) -> Key {
    (0..depth).map(|i| (k >> (depth - 1 - i)) & 1 == 1).collect()
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! GGM puncturable PRF over `{0,1}^depth` with the TurboSHAKE256 length-doubling PRG.
//!
//! A key is a set of subtree roots covering the non-punctured domain; `puncture(x)` replaces
//! the root covering `x` by the siblings of `x`'s path, so `eval(x)` becomes underivable from
//! the remaining key while every other point keeps its value.

use zeroize::Zeroize;
use crate::turboshake::{ds, TurboShake256};

pub type Seed = [u8; 32];

pub fn prg(seed: &Seed) -> (Seed, Seed) {
    let mut h = TurboShake256::new(ds::GGM_PRG);
    h.absorb(seed);
    let mut out = [0u8; 64];
    h.squeeze(&mut out);
    (out[..32].try_into().unwrap(), out[32..].try_into().unwrap())
}

#[derive(Clone)]
struct Node {
    level: u32,
    prefix: u64,
    seed: Seed,
}

impl Drop for Node {
    fn drop(&mut self) { self.seed.zeroize(); }
}

#[derive(Clone)]
pub struct GgmKey {
    depth: u32,
    nodes: Vec<Node>,
}

impl GgmKey {
    pub fn new(root: Seed, depth: u32) -> Self {
        assert!(depth >= 1 && depth <= 63);
        Self { depth, nodes: vec![Node { level: 0, prefix: 0, seed: root }] }
    }

    /// Construct a punctured `GgmKey` directly from the `depth` co-path sibling seeds recovered
    /// via 2-party 1-out-of-2 OT along `punctured_x`, without the receiver ever holding `root`.
    pub fn from_copath_siblings(depth: u32, punctured_x: u64, siblings: &[(u32, u64, Seed)]) -> Self {
        assert!(depth >= 1 && depth <= 63);
        assert!(punctured_x < (1u64 << depth));
        assert_eq!(siblings.len(), depth as usize, "co-path must contain exactly one sibling per level");
        let mut nodes = Vec::with_capacity(depth as usize);
        for (lvl, &(level, prefix, seed)) in siblings.iter().enumerate() {
            let lvl_u32 = lvl as u32;
            assert_eq!(level, lvl_u32 + 1, "co-path level mismatch at {lvl}");
            let expected_sib = (punctured_x >> (depth - 1 - lvl_u32)) ^ 1;
            assert_eq!(prefix, expected_sib, "co-path prefix must be off-path sibling of punctured_x");
            nodes.push(Node { level, prefix, seed });
        }
        let key = Self { depth, nodes };
        debug_assert!(key.eval(punctured_x).is_none());
        key
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }

    fn covering(&self, x: u64) -> Option<usize> {
        self.nodes.iter().position(|n| (x >> (self.depth - n.level)) == n.prefix)
    }

    pub fn eval(&self, x: u64) -> Option<Seed> {
        assert!(x < (1u64 << self.depth));
        let n = &self.nodes[self.covering(x)?];
        let mut s = n.seed;
        for lvl in n.level..self.depth {
            let (l, r) = prg(&s);
            s = if (x >> (self.depth - 1 - lvl)) & 1 == 0 { l } else { r };
        }
        Some(s)
    }

    /// Removes `x` from the key's domain. Returns `false` if `x` was already punctured.
    pub fn puncture(&mut self, x: u64) -> bool {
        let Some(idx) = self.covering(x) else { return false };
        let mut s = self.nodes[idx].seed;
        let level = self.nodes[idx].level;
        self.nodes[idx].seed.zeroize();
        self.nodes.swap_remove(idx);
        for lvl in level..self.depth {
            let (l, r) = prg(&s);
            let bit = (x >> (self.depth - 1 - lvl)) & 1;
            let prefix = x >> (self.depth - 1 - lvl);
            let (keep, sib) = if bit == 0 { (l, r) } else { (r, l) };
            self.nodes.push(Node { level: lvl + 1, prefix: prefix ^ 1, seed: sib });
            s = keep;
        }
        // overwrite the derived path seed before it goes out of scope
        s.zeroize();
        true
    }

    pub fn size_bytes(&self) -> usize {
        self.nodes.len() * (32 + 8 + 4)
    }

    pub fn num_nodes(&self) -> usize {
        self.nodes.len()
    }
}

/// Full expansion of a depth-`depth` GGM tree into its `2^depth` leaves (index order).
pub fn expand_all(root: &Seed, depth: u32) -> Vec<Seed> {
    let mut level = vec![*root];
    for _ in 0..depth {
        let mut next = Vec::with_capacity(level.len() * 2);
        for s in &level {
            let (l, r) = prg(s);
            next.push(l);
            next.push(r);
        }
        level.zeroize();
        level = next;
    }
    level
}

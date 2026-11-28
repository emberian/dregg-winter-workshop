//! FORS (FIPS 205 section 8): `k` trees of height `a` over secrets derived from `SK.seed`.

use super::hash::{Adrs, FORS_PRF, FORS_ROOTS, FORS_TREE, KeccakTrace, path_fold, th, th_digests};
use super::wots::OtsKey;
use super::{Digest, FORS_HEIGHT, FORS_TREES};

/// One tree's opening: the selected leaf's secret and its authentication path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForsTreeOpening {
    pub secret: Digest,
    pub path: [Digest; FORS_HEIGHT],
}

pub type ForsOpening = [ForsTreeOpening; FORS_TREES];

pub fn fors_adrs(idx: u64, t: u32) -> Adrs {
    OtsKey::of_index(0, idx).adrs(t)
}

/// Address of node `j` at height `z` of tree `c` (tree indices count across trees).
pub fn node_adrs(idx: u64, c: usize, z: usize, j: usize) -> Adrs {
    fors_adrs(idx, FORS_TREE).with_tree_height(z as u32).with_tree_index(((c << (FORS_HEIGHT - z)) + j) as u32)
}

/// Address of the PRF deriving the secret of leaf `s` of tree `c`.
pub fn secret_adrs(idx: u64, c: usize, s: usize) -> Adrs {
    fors_adrs(idx, FORS_PRF).with_tree_index(((c << FORS_HEIGHT) + s) as u32)
}

pub fn leaf(pk_seed: &Digest, idx: u64, c: usize, s: usize, secret: &Digest, t: &mut impl KeccakTrace) -> Digest {
    th(pk_seed, &node_adrs(idx, c, 0, s), secret, t)
}

pub fn node(pk_seed: &Digest, idx: u64, c: usize, z: usize, j: usize, children: &[Digest; 2], t: &mut impl KeccakTrace) -> Digest {
    th_digests(pk_seed, &node_adrs(idx, c, z, j), children, t)
}

/// `T_k` over the roots.
pub fn key(pk_seed: &Digest, idx: u64, roots: &[Digest; FORS_TREES], t: &mut impl KeccakTrace) -> Digest {
    th_digests(pk_seed, &fors_adrs(idx, FORS_ROOTS), roots, t)
}

/// `fors_pkFromSig`.
pub fn recover(pk_seed: &Digest, idx: u64, leaves: &[usize; FORS_TREES], opening: &ForsOpening, t: &mut impl KeccakTrace) -> Digest {
    let mut roots = [[0u8; 16]; FORS_TREES];
    for c in 0..FORS_TREES {
        let (s, tree) = (leaves[c], &opening[c]);
        let l = leaf(pk_seed, idx, c, s, &tree.secret, t);
        roots[c] = path_fold(l, s, &tree.path, |z, j, pair| node(pk_seed, idx, c, z, j, pair, t));
    }
    key(pk_seed, idx, &roots, t)
}

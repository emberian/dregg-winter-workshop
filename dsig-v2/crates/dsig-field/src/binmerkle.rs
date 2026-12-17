//! The binary proof system's addressed Merkle hashes on the stack (`notes/wire.md` 3.1), the
//! allocation-free core that `dsig_binfield::merkle` re-exports and on-chain verifiers call.
//!
//! A digest is `w` bytes, `w` one of [`DigestWidth`] (32, 40 or 48: the security tier fixes it),
//! held in a [`Digest48`] whose bytes from `w` on are zero.
//!
//! - **Leaf** at horizontal `index` (`< 2^56`) of stage `tree` (`< 256`):
//!   `TurboSHAKE256(data | le64((tree << 56) | index), 0x1A, w)`.
//! - **Internal node** at `level >= 1`, horizontal `index`, stage `tree`:
//!   `TurboSHAKE256(left[..w] | right[..w] | le64(tree) | le64(level) | le64(index), 0x1B, w)`
//!   (`2w + 24` bytes, one permutation at every width).

use crate::keccak::{DOMAIN_LEAF, Digest48, Sponge, hash_addressed_node};

/// The width of a binary-system Merkle digest. `W48` against a `2^64`-query quantum adversary
/// (`Standard128`, `Qrom148`) and a `2^64`-query classical one at `2^-192` a round
/// (`Classical128`); `W32` for `Everyday80` and the comparison profile `common128`; `W40` (one
/// `GF(2^320)` element) is implemented and priced but no tier's.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum DigestWidth {
    W32,
    W40,
    #[default]
    W48,
}

impl DigestWidth {
    pub const ALL: [Self; 3] = [Self::W32, Self::W40, Self::W48];

    /// Bytes of a digest.
    pub const fn bytes(self) -> usize {
        match self {
            Self::W32 => 32,
            Self::W40 => 40,
            Self::W48 => 48,
        }
    }

    /// Little-endian 64-bit words of a digest.
    pub const fn words(self) -> usize {
        self.bytes() / 8
    }

    /// The width's code in a parameter descriptor: `0` for `W48`, so 48-byte descriptors are
    /// unchanged, `1` for `W32`, `2` for `W40`.
    pub const fn code(self) -> u64 {
        match self {
            Self::W48 => 0,
            Self::W32 => 1,
            Self::W40 => 2,
        }
    }

    /// The width of `bytes`-byte digests.
    pub const fn of_bytes(bytes: usize) -> Option<Self> {
        match bytes {
            32 => Some(Self::W32),
            40 => Some(Self::W40),
            48 => Some(Self::W48),
            _ => None,
        }
    }

    /// Whether `d` is a digest of this width: its bytes from `w` on are zero.
    pub fn holds(self, d: &Digest48) -> bool {
        d[self.bytes()..].iter().all(|&b| b == 0)
    }
}

/// Pack `(tree, index)` into the single trailing `u64` leaf-address word `(tree << 56) | index`.
#[inline(always)]
pub const fn bin_leaf_addr(tree: u64, index: u64) -> u64 {
    assert!(tree < 256 && index < (1u64 << 56), "binary Merkle leaf address out of range");
    (tree << 56) | index
}

/// The addressed node hash at `level >= 1`.
#[inline]
pub fn bin_hash_node(width: DigestWidth, tree: u64, level: u32, index: u64, left: &Digest48, right: &Digest48) -> Digest48 {
    debug_assert!(level >= 1, "internal Merkle node level must be >= 1");
    hash_addressed_node(width, tree, level, index, left, right)
}

fn finish_leaf(width: DigestWidth, sponge: Sponge) -> Digest48 {
    let mut out = [0u8; 48];
    sponge.finalize_into(DOMAIN_LEAF, &mut out[..width.bytes()]);
    out
}

/// The addressed leaf hash of a byte string.
#[inline]
pub fn bin_hash_leaf(width: DigestWidth, tree: u64, index: u64, bytes: &[u8]) -> Digest48 {
    let mut sponge = Sponge::new(12);
    sponge.absorb(bytes);
    sponge.absorb_u64(bin_leaf_addr(tree, index));
    finish_leaf(width, sponge)
}

/// The addressed leaf hash of little-endian words (a fiber of `GF(2^64)` or `GF(2^320)` limbs as
/// the wire writes them): the same bytes as [`bin_hash_leaf`] of their little-endian encoding.
#[inline]
pub fn bin_hash_leaf_words(width: DigestWidth, tree: u64, index: u64, words: &[u64]) -> Digest48 {
    let mut sponge = Sponge::new(12);
    for &w in words {
        sponge.absorb_u64(w);
    }
    sponge.absorb_u64(bin_leaf_addr(tree, index));
    finish_leaf(width, sponge)
}

/// The node above leaf `index` of stage `tree` that `path` (its siblings from level 0 up) climbs
/// to: step `step` hashes the parent at `level = step + 1` and horizontal index `index >> (step + 1)`.
pub fn bin_climb_path(width: DigestWidth, tree: u64, index: usize, leaf: Digest48, path: &[Digest48]) -> Digest48 {
    let mut node = leaf;
    for (step, sibling) in path.iter().enumerate() {
        let lvl = (step + 1) as u32;
        let parent_idx = (index >> (step + 1)) as u64;
        node = if (index >> step) & 1 == 0 {
            bin_hash_node(width, tree, lvl, parent_idx, &node, sibling)
        } else {
            bin_hash_node(width, tree, lvl, parent_idx, sibling, &node)
        };
    }
    node
}

/// A one-leaf opening of a tree of height `path.len()`: the root it climbs to, `None` when
/// `index` is not a leaf of that tree (`bin_root_from_opening` with one leaf).
pub fn bin_root_from_path(width: DigestWidth, tree: u64, index: usize, leaf: Digest48, path: &[Digest48]) -> Option<Digest48> {
    if path.len() >= usize::BITS as usize || index >> path.len() != 0 {
        return None;
    }
    Some(bin_climb_path(width, tree, index, leaf, path))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::{DOMAIN_NODE, turboshake256};

    /// At each width a node is TurboSHAKE256 of `left[..w] | right[..w] | tree | level | index`
    /// squeezed to `w` bytes and zero-padded, and a leaf is the `w`-byte prefix of the 48-byte leaf.
    #[test]
    fn node_and_leaf_are_turboshake_at_every_width() {
        let left: Digest48 = core::array::from_fn(|i| i as u8 + 1);
        let right: Digest48 = core::array::from_fn(|i| 200 - i as u8);
        for width in DigestWidth::ALL {
            let w = width.bytes();
            let (mut l, mut r) = (left, right);
            l[w..].fill(0);
            r[w..].fill(0);
            let mut input = [0u8; 120];
            input[..w].copy_from_slice(&l[..w]);
            input[w..2 * w].copy_from_slice(&r[..w]);
            for (i, x) in [3u64, 5, 9].into_iter().enumerate() {
                input[2 * w + 8 * i..2 * w + 8 * i + 8].copy_from_slice(&x.to_le_bytes());
            }
            let mut want = [0u8; 48];
            turboshake256(&input[..2 * w + 24], DOMAIN_NODE, &mut want[..w]);
            let got = bin_hash_node(width, 3, 5, 9, &l, &r);
            assert_eq!(got, want, "{width:?}");
            assert!(width.holds(&got));

            let leaf48 = bin_hash_leaf(DigestWidth::W48, 2, 7, b"fiber");
            let leaf = bin_hash_leaf(width, 2, 7, b"fiber");
            assert_eq!(leaf[..w], leaf48[..w]);
            assert!(width.holds(&leaf));
        }
    }

    /// Different widths give different nodes over the same children.
    #[test]
    fn widths_give_distinct_nodes() {
        let zero = [0u8; 48];
        let a = bin_hash_node(DigestWidth::W32, 0, 1, 0, &zero, &zero);
        let b = bin_hash_node(DigestWidth::W40, 0, 1, 0, &zero, &zero);
        let c = bin_hash_node(DigestWidth::W48, 0, 1, 0, &zero, &zero);
        assert!(a[..32] != b[..32] && b[..40] != c[..40] && a[..32] != c[..32]);
    }
}

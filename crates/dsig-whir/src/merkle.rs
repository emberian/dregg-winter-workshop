//! WHIR leaf hashers over 32-byte tree-salted, index-tweaked `TurboSHAKE256` Merkle trees
//! (`TurboSHAKE256(tree_salt || idx || payload)`), streaming straight into a stack [`Sponge`] with
//! zero heap allocation per leaf.

pub use dsig_field::keccak::{DIGEST32_BYTES as DIGEST_BYTES, Digest32 as Digest};
pub use dsig_field::merkle::{
    SaltedMerkleTree as MerkleTree, hash_leaves32 as hash_leaves,
    salted_root_from_opening as root_from_opening,
};

use dsig_field::keccak::{DOMAIN_SALTED_LEAF, Sponge};
use dsig_field::{Ext5, Fp};

/// Deterministic initial tree salt for non-ZK commitments (ZK commitments use their random 32-byte
/// `tree_nonce` directly).
pub fn derive_salt0(descriptor: &[u8]) -> [u8; 32] {
    let mut sponge = Sponge::new(12);
    sponge.absorb(b"dsig-whir/salt0");
    sponge.absorb(descriptor);
    let mut out = [0u8; 32];
    sponge.finalize_into(DOMAIN_SALTED_LEAF, &mut out);
    out
}

/// The initial-round leaf `TurboSHAKE256(tree_salt || leaf_idx_le || [salt] || values || [mask])`
/// (salt and mask present in zero-knowledge mode), 32-byte digest, zero heap allocations.
pub fn hash_leaf0(
    tree_salt: &[u8; 32],
    leaf_idx: u64,
    salt: Option<&[u8; 32]>,
    values: &[Fp],
    mask: Option<Ext5>,
) -> Digest {
    let mut sponge = Sponge::new(12);
    sponge.absorb(tree_salt);
    sponge.absorb(&leaf_idx.to_le_bytes());
    if let Some(s) = salt {
        sponge.absorb(s);
    }
    for v in values {
        sponge.absorb(&v.to_bytes());
    }
    if let Some(m) = mask {
        sponge.absorb(&m.to_bytes());
    }
    let mut out = [0u8; DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_SALTED_LEAF, &mut out);
    out
}

/// A later-round leaf `TurboSHAKE256(tree_salt || leaf_idx_le || values)`, 32-byte digest,
/// zero heap allocations.
#[inline]
pub fn hash_leaf_ext(tree_salt: &[u8; 32], leaf_idx: u64, values: &[Ext5]) -> Digest {
    let mut sponge = Sponge::new(12);
    sponge.absorb(tree_salt);
    sponge.absorb(&leaf_idx.to_le_bytes());
    for v in values {
        sponge.absorb(&v.to_bytes());
    }
    let mut out = [0u8; DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_SALTED_LEAF, &mut out);
    out
}

/// Hash `count` `Ext5` elements produced by `elem(x)` directly into a 32-byte salted,
/// index-tweaked leaf digest without collecting into a temporary `Vec<Ext5>`.
#[inline]
pub fn hash_leaf_ext_iter(
    tree_salt: &[u8; 32],
    leaf_idx: u64,
    count: usize,
    elem: impl Fn(usize) -> Ext5,
) -> Digest {
    let mut sponge = Sponge::new(12);
    sponge.absorb(tree_salt);
    sponge.absorb(&leaf_idx.to_le_bytes());
    for x in 0..count {
        sponge.absorb(&elem(x).to_bytes());
    }
    let mut out = [0u8; DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_SALTED_LEAF, &mut out);
    out
}

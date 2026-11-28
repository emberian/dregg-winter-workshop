//! WHIR leaf hashers over the shared [`dsig_field::merkle`] 50-byte `TurboSHAKE256` tree.

pub use dsig_field::merkle::{MerkleTree, hash_leaves, root_from_opening};

use dsig_field::keccak::{Digest, hash_leaf};
use dsig_field::merkle::hash_field_leaf;
use dsig_field::{Ext5, Fp};

/// The initial-round leaf `hash_leaf(tree_nonce | salt | values | mask)` (nonce, salt and mask
/// present in zero-knowledge mode).
pub fn hash_leaf0(
    nonce: Option<&[u8; 32]>,
    salt: Option<&[u8; 32]>,
    values: &[Fp],
    mask: Option<Ext5>,
) -> Digest {
    let mut buf = Vec::with_capacity(64 + 8 * values.len() + 40);
    if let Some(n) = nonce {
        buf.extend_from_slice(n);
    }
    if let Some(s) = salt {
        buf.extend_from_slice(s);
    }
    for v in values {
        buf.extend_from_slice(&v.to_bytes());
    }
    if let Some(m) = mask {
        buf.extend_from_slice(&m.to_bytes());
    }
    hash_leaf(&buf)
}

/// A later-round leaf `hash_leaf(values)`.
#[inline]
pub fn hash_leaf_ext(values: &[Ext5]) -> Digest {
    hash_field_leaf(values)
}

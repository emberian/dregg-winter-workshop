//! Binary-field leaf hashers and re-exports over [`dsig_field::merkle`].

pub use dsig_field::merkle::{MerkleTree, hash_leaves, root_from_opening};

use dsig_field::keccak::Digest;
use dsig_field::merkle::hash_field_leaf;

use crate::ext::BinExt;
use crate::gf64::GF2_64;

#[inline]
pub fn hash_leaf_gf64(values: &[GF2_64]) -> Digest {
    hash_field_leaf(values)
}

#[inline]
pub fn hash_leaf_ext(values: &[BinExt]) -> Digest {
    hash_field_leaf(values)
}

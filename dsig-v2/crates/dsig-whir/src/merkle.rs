//! WHIR leaf hashers over the shared [`dsig_field::merkle`] 50-byte (`400`-bit) `TurboSHAKE256`
//! Merkle tree, streaming straight into a stack [`Sponge`] with zero heap allocation per leaf.
//!
//! 400-bit digests give `>= 195` bits of `[CDHZ25]` QROM BHT collision security (`6380 t^3 / 2^400`)
//! and `200` bits of Carolan–Majenz QIPM sponge collision security (`32 T^3 / 2^400`) at `t = 2^64`,
//! while keeping two children (`100 B < 136 B` rate) inside a single 12-round Keccak permutation.

pub use dsig_field::keccak::{DIGEST_BYTES, Digest};
pub use dsig_field::merkle::{MerkleTree, hash_leaves, root_from_opening};

use dsig_field::keccak::{DOMAIN_LEAF, Sponge};
use dsig_field::merkle::hash_field_leaf;
use dsig_field::{Ext5, Fp};

/// The initial-round leaf `hash_leaf(tree_nonce | salt | values | mask)` (nonce, salt and mask
/// present in zero-knowledge mode), 50-byte (`400`-bit) digest, zero heap allocations.
pub fn hash_leaf0(
    nonce: Option<&[u8; 32]>,
    salt: Option<&[u8; 32]>,
    values: &[Fp],
    mask: Option<Ext5>,
) -> Digest {
    let mut sponge = Sponge::new(12);
    if let Some(n) = nonce {
        sponge.absorb(n);
    }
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
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// A later-round leaf `hash_leaf(values)`, 50-byte (`400`-bit) digest, zero heap allocations.
#[inline]
pub fn hash_leaf_ext(values: &[Ext5]) -> Digest {
    hash_field_leaf(values)
}

/// Hash `count` `Ext5` elements produced by `elem(x)` directly into a 50-byte (`400`-bit) leaf
/// digest without collecting into a temporary `Vec<Ext5>`.
#[inline]
pub fn hash_leaf_ext_iter(count: usize, elem: impl Fn(usize) -> Ext5) -> Digest {
    let mut sponge = Sponge::new(12);
    for x in 0..count {
        sponge.absorb(&elem(x).to_bytes());
    }
    let mut out = [0u8; DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

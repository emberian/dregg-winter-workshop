//! Stateful XMSS over the `leanSPHINCS` primitives: a WOTS+C one-time key (`w = 2`, `v = 64`,
//! target sum `128`) under a height-[`XMSS_HEIGHT`] Merkle tree, every hash the FIPS 205 tweakable
//! `Trunc_16(Keccak-256(PK.seed | ADRS | M))`.
//!
//! A key is one bottom-layer tree of the `leanSPHINCS` hypertree (`layer 0`, tree index
//! `tree`), so its WOTS+C keys, chains and Merkle nodes are byte-identical to that tree's. Unlike
//! `leanSPHINCS`, the signer chooses the leaf (stateful: one leaf per message), and the message is
//! first compressed to `n = 16` bytes by a tweakable hash under the otherwise unused address type
//! [`XMSS_MSG`]. This is the Keccak instantiation of the XMSS shape; it is not byte-compatible with
//! XMSS instantiations over other hashes.
//!
//! [`verify_traced`] records the input state of each of the [`XMSS_VERIFY_PERMUTATIONS`] = 82
//! `Keccak-f[1600]` permutations a verification performs.

use dsig_field::keccak::permutations;

use crate::sphincs::hash::{Adrs, KeccakTrace, PREFIX_LEN, TREE, path_fold, th, th_digests};
use crate::sphincs::scheme::{ExpandedKey, SecretCut, tree_levels};
use crate::sphincs::wots::{self, OtsKey};
use crate::sphincs::{CHAIN_LEN, COUNTER_LEN, Digest, LAYER_HEIGHTS, MESSAGE_LEN, Message, N, SecretKey, TARGET_SUM, V};

/// Merkle height of an XMSS key (`leanSPHINCS` bottom layer): `256` one-time keys.
pub const XMSS_HEIGHT: usize = LAYER_HEIGHTS[0];
/// Leaves (one-time signatures) of a key.
pub const XMSS_LEAVES: usize = 1 << XMSS_HEIGHT;
/// `ADRS` type of the message compression (types `0..=7` are FIPS 205 / `leanSPHINCS`).
pub const XMSS_MSG: u32 = 8;

/// Permutations of one verification: message compression, WOTS+C encoding, `v * (2^w - 1) - T`
/// chain steps, the leaf `T_v` hash, and `XMSS_HEIGHT` Merkle nodes.
pub const XMSS_VERIFY_PERMUTATIONS: usize = permutations(PREFIX_LEN + MESSAGE_LEN)
    + permutations(PREFIX_LEN + N + COUNTER_LEN)
    + (V * (CHAIN_LEN - 1) - TARGET_SUM)
    + permutations(PREFIX_LEN + V * N)
    + XMSS_HEIGHT * permutations(PREFIX_LEN + 2 * N);

const _: () = assert!(XMSS_VERIFY_PERMUTATIONS == 82);

/// `PK.seed`, the tree root and the hypertree tree index the key's addresses carry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct XmssPublicKey {
    pub pk_seed: Digest,
    pub root: Digest,
    pub tree: u64,
}

impl XmssPublicKey {
    pub fn to_bytes(&self) -> [u8; 2 * N + 8] {
        let mut out = [0; 2 * N + 8];
        out[..N].copy_from_slice(&self.pk_seed);
        out[N..2 * N].copy_from_slice(&self.root);
        out[2 * N..].copy_from_slice(&self.tree.to_be_bytes());
        out
    }
}

/// Leaf index, WOTS+C counter, chain values and authentication path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XmssSignature {
    pub leaf: u32,
    pub counter: u32,
    pub wots: [Digest; V],
    pub path: [Digest; XMSS_HEIGHT],
}

/// A signing key: the expanded `leanSPHINCS` secret, a tree index and the cached tree levels.
pub struct XmssKey {
    cut: ExpandedKey,
    tree: u64,
    levels: Vec<Vec<Digest>>,
}

fn ots_key(tree: u64, leaf: u32) -> OtsKey {
    OtsKey { layer: 0, tree, leaf }
}

fn message_digest(pk_seed: &Digest, tree: u64, leaf: u32, m: &Message, t: &mut impl KeccakTrace) -> Digest {
    let adrs = Adrs::new(0, tree).with_type(XMSS_MSG).with_key_pair(leaf);
    th(pk_seed, &adrs, m, t)
}

fn node(pk_seed: &Digest, tree: u64, z: usize, j: usize, children: &[Digest; 2], t: &mut impl KeccakTrace) -> Digest {
    let adrs = Adrs::new(0, tree).with_type(TREE).with_tree_height(z as u32).with_tree_index(j as u32);
    th_digests(pk_seed, &adrs, children, t)
}

impl XmssKey {
    /// Key generation: `2^8` WOTS+C public keys and their Merkle tree.
    pub fn generate(sk_seed: &SecretKey, tree: u64) -> Self {
        let cut = ExpandedKey::new(sk_seed);
        let levels = tree_levels(&cut, &ots_key(tree, 0));
        debug_assert_eq!(levels.len(), XMSS_HEIGHT + 1);
        Self { cut, tree, levels }
    }

    pub fn public_key(&self) -> XmssPublicKey {
        XmssPublicKey { pk_seed: self.cut.pk_seed, root: self.levels[XMSS_HEIGHT][0], tree: self.tree }
    }

    /// Sign `m` with one-time key `leaf`. The caller owns the state: signing two messages with
    /// the same leaf reveals more than one WOTS+C opening of that key.
    ///
    /// # Panics
    /// If `leaf >= XMSS_LEAVES`, or no counter below `C_max` gives a codeword.
    pub fn sign(&self, leaf: u32, m: &Message) -> XmssSignature {
        assert!((leaf as usize) < XMSS_LEAVES);
        let pk_seed = self.cut.pk_seed;
        let key = ots_key(self.tree, leaf);
        let d = message_digest(&pk_seed, self.tree, leaf, m, &mut ());
        let (counter, x) = wots::least_counter(&pk_seed, &key, &d).expect("a codeword within C_max counters");
        let wots = self.cut.wots_open(&key, &x);
        let path = core::array::from_fn(|z| self.levels[z][(leaf as usize >> z) ^ 1]);
        XmssSignature { leaf, counter, wots, path }
    }
}

/// Verification, recording every permutation input state into `trace`.
pub fn verify_traced(pk: &XmssPublicKey, m: &Message, sig: &XmssSignature, trace: &mut impl KeccakTrace) -> bool {
    if sig.leaf as usize >= XMSS_LEAVES {
        return false;
    }
    let key = ots_key(pk.tree, sig.leaf);
    let d = message_digest(&pk.pk_seed, pk.tree, sig.leaf, m, trace);
    let Some(leaf) = wots::recover_leaf(&pk.pk_seed, &key, &d, sig.counter, &sig.wots, trace) else {
        return false;
    };
    let root = path_fold(leaf, sig.leaf as usize, &sig.path, |z, j, pair| node(&pk.pk_seed, pk.tree, z, j, pair, trace));
    root == pk.root
}

pub fn verify(pk: &XmssPublicKey, m: &Message, sig: &XmssSignature) -> bool {
    verify_traced(pk, m, sig, &mut ())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn xmss_signs_verifies_and_rejects() {
        let key = XmssKey::generate(&[7u8; 32], 3);
        let pk = key.public_key();
        // The key is the `leanSPHINCS` bottom tree with the same index.
        let ht = tree_levels(&ExpandedKey::new(&[7u8; 32]), &ots_key(3, 0));
        assert_eq!(pk.root, ht[XMSS_HEIGHT][0]);

        let m: Message = core::array::from_fn(|i| i as u8);
        let sig = key.sign(17, &m);
        let mut trace = Vec::new();
        assert!(verify_traced(&pk, &m, &sig, &mut trace));
        assert_eq!(trace.len(), XMSS_VERIFY_PERMUTATIONS);

        let mut other = m;
        other[0] ^= 1;
        assert!(!verify(&pk, &other, &sig));
        let mut moved = sig.clone();
        moved.leaf = 18;
        assert!(!verify(&pk, &m, &moved));
        let mut bad = sig.clone();
        bad.wots[5][0] ^= 1;
        assert!(!verify(&pk, &m, &bad));
        let mut bad = sig;
        bad.path[7][15] ^= 0x80;
        assert!(!verify(&pk, &m, &bad));
    }
}

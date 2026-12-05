//! Keys, signatures, the message digest and the three algorithms.
//!
//! Signing is written once, against [`SecretCut`]: the narrow interface through which every
//! secret-dependent value is obtained. Everything above the cut (tree nodes, counters, the
//! digest) is public computation. [`ExpandedKey`] implements the cut by hashing `SK.seed`
//! directly; the threshold signer implements it by multi-party computation, and both produce
//! the same bytes.

use dsig_field::par;

use super::fors::{self, ForsOpening, ForsTreeOpening};
use super::hash::{Hasher, KeccakTrace, TREE, WOTS_PRF, h_msg, path_fold, prf, prf_msg, th_digests, truncate};
use super::wots::{self, OtsKey};
use super::*;

/// `PK.seed | PK.root`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PublicKey {
    pub pk_seed: Digest,
    pub root: Digest,
}

impl PublicKey {
    pub fn to_bytes(&self) -> [u8; PUB_KEY_SIZE] {
        let mut out = [0; PUB_KEY_SIZE];
        out[..N].copy_from_slice(&self.pk_seed);
        out[N..].copy_from_slice(&self.root);
        out
    }

    pub fn from_bytes(b: &[u8; PUB_KEY_SIZE]) -> Self {
        Self { pk_seed: b[..N].try_into().unwrap(), root: b[N..].try_into().unwrap() }
    }
}

/// A signature: randomizer `R`, the FORS openings, and per layer (bottom first) the encoding
/// counter, the chain values and the authentication path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub randomizer: Digest,
    pub fors: ForsOpening,
    pub counters: [u32; LAYERS],
    pub wots: [[Digest; V]; LAYERS],
    pub paths: [Digest; H],
}

fn path_range(layer: usize) -> core::ops::Range<usize> {
    let start = LAYER_HEIGHTS[..layer].iter().sum();
    start..start + LAYER_HEIGHTS[layer]
}

impl Signature {
    pub fn path(&self, layer: usize) -> &[Digest] {
        &self.paths[path_range(layer)]
    }

    /// The specification's serialization: `R`, the FORS openings (secret then path, per tree),
    /// then per layer bottom-up its big-endian counter, chain values and path.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SIG_SIZE);
        out.extend_from_slice(&self.randomizer);
        for tree in &self.fors {
            out.extend_from_slice(&tree.secret);
            out.extend_from_slice(tree.path.as_flattened());
        }
        for layer in 0..LAYERS {
            out.extend_from_slice(&self.counters[layer].to_be_bytes());
            out.extend_from_slice(self.wots[layer].as_flattened());
            out.extend_from_slice(self.path(layer).as_flattened());
        }
        debug_assert_eq!(out.len(), SIG_SIZE);
        out
    }

    /// Exactly [`SIG_SIZE`] bytes, else `None`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SIG_SIZE {
            return None;
        }
        let mut at = 0;
        let mut take = |len: usize| {
            at += len;
            &bytes[at - len..at]
        };
        let digest = |b: &[u8]| -> Digest { b.try_into().unwrap() };
        let randomizer = digest(take(N));
        let fors = core::array::from_fn(|_| ForsTreeOpening {
            secret: digest(take(N)),
            path: core::array::from_fn(|_| digest(take(N))),
        });
        let mut counters = [0; LAYERS];
        let mut wots = [[[0; N]; V]; LAYERS];
        let mut paths = [[0; N]; H];
        for layer in 0..LAYERS {
            counters[layer] = u32::from_be_bytes(take(COUNTER_LEN).try_into().unwrap());
            for w in wots[layer].iter_mut() {
                *w = digest(take(N));
            }
            for p in &mut paths[path_range(layer)] {
                *p = digest(take(N));
            }
        }
        Some(Self { randomizer, fors, counters, wots, paths })
    }
}

/// The index and FORS leaves an `H_msg` output spells (FIPS 205 Algorithm 19).
pub fn digest_fields(digest: &[u8; 32 * DIGEST_CALLS]) -> (u64, [usize; FORS_TREES]) {
    let bit = |p: usize| usize::from(digest[p / 8] >> (7 - p % 8) & 1);
    let leaves = core::array::from_fn(|c| (0..FORS_HEIGHT).fold(0, |v, j| v << 1 | bit(FORS_HEIGHT * c + j)));
    let int = |b: &[u8], bits: usize| b.iter().fold(0u64, |v, &x| v << 8 | u64::from(x)) & ((1 << bits) - 1);
    let tree = int(&digest[MD_BYTES..MD_BYTES + TREE_INDEX_BYTES], H - LAYER_HEIGHTS[0]);
    let leaf = int(&digest[MD_BYTES + TREE_INDEX_BYTES..DIGEST_BYTES], LAYER_HEIGHTS[0]);
    (tree << LAYER_HEIGHTS[0] | leaf, leaves)
}

/// Node `j` at height `z` of the hypertree tree holding `key`.
fn tree_node(pk_seed: &Digest, key: &OtsKey, z: usize, j: usize, children: &[Digest; 2], t: &mut impl KeccakTrace) -> Digest {
    let adrs = key.tree_adrs().with_type(TREE).with_tree_height(z as u32).with_tree_index(j as u32);
    th_digests(pk_seed, &adrs, children, t)
}

/// Levels of a binary tree over `leaves`, leaves first, root last.
fn merkle_levels(leaves: Vec<Digest>, node: impl Fn(usize, usize, &[Digest; 2]) -> Digest + Sync) -> Vec<Vec<Digest>> {
    let mut levels = vec![leaves];
    while levels.last().unwrap().len() > 1 {
        let below = levels.last().unwrap();
        let z = levels.len();
        let up = par::map_range(below.len() / 2, 64, |j| node(z, j, &[below[2 * j], below[2 * j + 1]]));
        levels.push(up);
    }
    levels
}

/// Every secret-dependent value signing needs. Implementations must be deterministic
/// functions of the secret key.
pub trait SecretCut: Sync {
    fn pk_seed(&self) -> Digest;
    /// `R = PRF_msg(SK.prf, PK.seed, M)`.
    fn randomizer(&self, m: &Message) -> Digest;
    /// The chain ends (public) of each one-time key.
    fn wots_ends(&self, keys: &[OtsKey]) -> Vec<[Digest; V]>;
    /// The chain values at positions `x` (revealed by a signature).
    fn wots_open(&self, key: &OtsKey, x: &[u8; V]) -> [Digest; V];
    /// `[c][s]`: the leaf hash `F(secret)` of leaf `s` of FORS tree `c` of instance `idx`.
    fn fors_leaves(&self, idx: u64) -> Vec<Vec<Digest>>;
    /// The secrets of the selected leaves (revealed).
    fn fors_secrets(&self, idx: u64, leaves: &[usize; FORS_TREES]) -> [Digest; FORS_TREES];
    /// The top tree's levels if the implementation keeps them (they are public).
    fn cached_top(&self) -> Option<&[Vec<Digest>]> {
        None
    }
}

/// `SK.seed` with `PK.seed = Trunc_n(H(tag | SK.seed | 0))` and `SK.prf = H(tag | SK.seed | 1)`.
pub struct ExpandedKey {
    pub sk_seed: SecretKey,
    pub sk_prf: [u8; 32],
    pub pk_seed: Digest,
}

impl ExpandedKey {
    pub fn new(sk_seed: &SecretKey) -> Self {
        let derive = |domain: u8| {
            let mut h = Hasher::new();
            h.update(SEED_TAG, &mut ()).update(sk_seed, &mut ()).update(&[domain], &mut ());
            h.finalize(&mut ())
        };
        Self { sk_seed: *sk_seed, sk_prf: derive(1), pk_seed: truncate(derive(0)) }
    }

    fn wots_secret(&self, key: &OtsKey, i: usize) -> Digest {
        prf(&self.pk_seed, &self.sk_seed, &key.adrs(WOTS_PRF).with_chain(i as u32))
    }
}

impl SecretCut for ExpandedKey {
    fn pk_seed(&self) -> Digest {
        self.pk_seed
    }

    fn randomizer(&self, m: &Message) -> Digest {
        prf_msg(&self.sk_prf, &self.pk_seed, m)
    }

    fn wots_ends(&self, keys: &[OtsKey]) -> Vec<[Digest; V]> {
        par::map_range(keys.len(), 8, |k| {
            let key = &keys[k];
            core::array::from_fn(|i| wots::chain(&self.pk_seed, key, i, 0, CHAIN_LEN - 1, self.wots_secret(key, i), &mut ()))
        })
    }

    fn wots_open(&self, key: &OtsKey, x: &[u8; V]) -> [Digest; V] {
        core::array::from_fn(|i| wots::chain(&self.pk_seed, key, i, 0, x[i] as usize, self.wots_secret(key, i), &mut ()))
    }

    fn fors_leaves(&self, idx: u64) -> Vec<Vec<Digest>> {
        let per_tree = 1 << FORS_HEIGHT;
        let flat = par::map_range(FORS_TREES * per_tree, 256, |k| {
            let (c, s) = (k / per_tree, k % per_tree);
            let secret = prf(&self.pk_seed, &self.sk_seed, &fors::secret_adrs(idx, c, s));
            fors::leaf(&self.pk_seed, idx, c, s, &secret, &mut ())
        });
        flat.chunks(per_tree).map(<[Digest]>::to_vec).collect()
    }

    fn fors_secrets(&self, idx: u64, leaves: &[usize; FORS_TREES]) -> [Digest; FORS_TREES] {
        core::array::from_fn(|c| prf(&self.pk_seed, &self.sk_seed, &fors::secret_adrs(idx, c, leaves[c])))
    }
}

/// The levels of the hypertree tree holding `key`.
pub fn tree_levels(cut: &impl SecretCut, key: &OtsKey) -> Vec<Vec<Digest>> {
    let pk_seed = cut.pk_seed();
    let keys: Vec<OtsKey> = (0..1u32 << LAYER_HEIGHTS[key.layer]).map(|leaf| OtsKey { leaf, ..*key }).collect();
    let ends = cut.wots_ends(&keys);
    let leaves = par::map_range(keys.len(), 16, |k| wots::leaf_hash(&pk_seed, &keys[k], &ends[k], &mut ()));
    merkle_levels(leaves, |z, j, pair| tree_node(&pk_seed, key, z, j, pair, &mut ()))
}

/// The public key of a secret-key cut.
pub fn public_key(cut: &impl SecretCut) -> PublicKey {
    let top = tree_levels(cut, &OtsKey::of_index(LAYERS - 1, 0));
    PublicKey { pk_seed: cut.pk_seed(), root: top[LAYER_HEIGHTS[LAYERS - 1]][0] }
}

pub fn key_gen(sk: &SecretKey) -> PublicKey {
    public_key(&ExpandedKey::new(sk))
}

/// Deterministic signing (`opt_rand = PK.seed`) against any [`SecretCut`].
///
/// # Panics
/// If no counter below `C_max` gives a codeword (probability below `2^-378193`).
pub fn sign_with(cut: &impl SecretCut, m: &Message) -> Signature {
    let pk_seed = cut.pk_seed();
    let top = match cut.cached_top() {
        Some(levels) => levels.to_vec(),
        None => tree_levels(cut, &OtsKey::of_index(LAYERS - 1, 0)),
    };
    let root = top[LAYER_HEIGHTS[LAYERS - 1]][0];
    let r = cut.randomizer(m);
    let (idx, leaves) = digest_fields(&h_msg(&r, &pk_seed, &root, m, &mut ()));
    let fors_leaves = cut.fors_leaves(idx);
    let secrets = cut.fors_secrets(idx, &leaves);
    let mut roots = [[0u8; N]; FORS_TREES];
    let fors: ForsOpening = core::array::from_fn(|c| {
        let levels = merkle_levels(fors_leaves[c].clone(), |z, j, pair| fors::node(&pk_seed, idx, c, z, j, pair, &mut ()));
        roots[c] = levels[FORS_HEIGHT][0];
        ForsTreeOpening { secret: secrets[c], path: core::array::from_fn(|z| levels[z][(leaves[c] >> z) ^ 1]) }
    });
    let mut signed = fors::key(&pk_seed, idx, &roots, &mut ());
    let mut counters = [0; LAYERS];
    let mut wots_sigs = [[[0; N]; V]; LAYERS];
    let mut paths = [[0; N]; H];
    let mut top = Some(top);
    for layer in 0..LAYERS {
        let key = OtsKey::of_index(layer, idx);
        let (c, x) = wots::least_counter(&pk_seed, &key, &signed).expect("a codeword within C_max counters");
        counters[layer] = c;
        wots_sigs[layer] = cut.wots_open(&key, &x);
        let levels = if layer == LAYERS - 1 { top.take().unwrap() } else { tree_levels(cut, &key) };
        for (z, p) in paths[path_range(layer)].iter_mut().enumerate() {
            *p = levels[z][(key.leaf as usize >> z) ^ 1];
        }
        signed = levels[LAYER_HEIGHTS[layer]][0];
    }
    Signature { randomizer: r, fors, counters, wots: wots_sigs, paths }
}

pub fn sign(sk: &SecretKey, m: &Message) -> Signature {
    sign_with(&ExpandedKey::new(sk), m)
}

/// Verification, recording every permutation input state into `trace`.
pub fn verify_traced(pk: &PublicKey, m: &Message, sig: &Signature, trace: &mut impl KeccakTrace) -> bool {
    let pk_seed = &pk.pk_seed;
    let (idx, leaves) = digest_fields(&h_msg(&sig.randomizer, pk_seed, &pk.root, m, trace));
    let mut signed = fors::recover(pk_seed, idx, &leaves, &sig.fors, trace);
    for layer in 0..LAYERS {
        let key = OtsKey::of_index(layer, idx);
        let Some(leaf) = wots::recover_leaf(pk_seed, &key, &signed, sig.counters[layer], &sig.wots[layer], trace) else {
            return false;
        };
        signed = path_fold(leaf, key.leaf as usize, sig.path(layer), |z, j, pair| tree_node(pk_seed, &key, z, j, pair, trace));
    }
    signed == pk.root
}

pub fn verify(pk: &PublicKey, m: &Message, sig: &Signature) -> bool {
    verify_traced(pk, m, sig, &mut ())
}

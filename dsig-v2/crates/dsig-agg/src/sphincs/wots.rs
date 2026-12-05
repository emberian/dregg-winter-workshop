//! WOTS+C: `v` chains of `2^w - 1` steps and a target-sum codeword in place of the checksum.

use super::hash::{Adrs, KeccakTrace, WOTS_ENC, WOTS_HASH, WOTS_PK, hasher, th, th_digests, truncate};
use super::{CHAIN_LEN, Digest, LAYER_HEIGHTS, TARGET_SUM, V, W};

/// The one-time key on hypertree layer `layer` (from the bottom), tree `tree`, leaf `leaf`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OtsKey {
    pub layer: usize,
    pub tree: u64,
    pub leaf: u32,
}

impl OtsKey {
    /// The key of `layer` on the path from bottom index `idx`.
    pub fn of_index(layer: usize, idx: u64) -> Self {
        let height = LAYER_HEIGHTS[layer];
        let e = idx >> LAYER_HEIGHTS[..layer].iter().sum::<usize>();
        Self { layer, tree: e >> height, leaf: (e & ((1 << height) - 1)) as u32 }
    }

    pub fn tree_adrs(&self) -> Adrs {
        Adrs::new(self.layer as u32, self.tree)
    }

    pub fn adrs(&self, t: u32) -> Adrs {
        self.tree_adrs().with_type(t).with_key_pair(self.leaf)
    }
}

/// `steps` steps of chain `i` from position `start`; a step's hash address is the position it
/// leaves.
pub fn chain(pk_seed: &Digest, key: &OtsKey, i: usize, start: usize, steps: usize, value: Digest, t: &mut impl KeccakTrace) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    let adrs = key.adrs(WOTS_HASH).with_chain(i as u32);
    (start..start + steps).fold(value, |cur, from| th(pk_seed, &adrs.with_hash(from as u32), &cur, t))
}

/// The leaf of a one-time key: `T_v` over its chain ends.
pub fn leaf_hash(pk_seed: &Digest, key: &OtsKey, ends: &[Digest; V], t: &mut impl KeccakTrace) -> Digest {
    th_digests(pk_seed, &key.adrs(WOTS_PK), ends, t)
}

/// `base_2b(D, w, v)`, most significant chunk first; a codeword iff the chunks sum to `T`.
pub fn codeword(digest: &Digest) -> Option<[u8; V]> {
    let d = u128::from_be_bytes(*digest);
    let x: [u8; V] = core::array::from_fn(|i| ((d >> (W * (V - 1 - i))) & (CHAIN_LEN as u128 - 1)) as u8);
    (x.iter().map(|&c| c as usize).sum::<usize>() == TARGET_SUM).then_some(x)
}

/// `Enc(K, M, c)`: the codeword of counter `c`, if it is one.
pub fn encode(pk_seed: &Digest, key: &OtsKey, message: &Digest, c: u32, t: &mut impl KeccakTrace) -> Option<[u8; V]> {
    let mut h = hasher(pk_seed, &key.adrs(WOTS_ENC), t);
    h.update(message, t).update(&c.to_be_bytes(), t);
    codeword(&truncate(h.finalize(t)))
}

/// The least admissible counter and its codeword (public data only).
pub fn least_counter(pk_seed: &Digest, key: &OtsKey, message: &Digest) -> Option<(u32, [u8; V])> {
    let mut h = hasher(pk_seed, &key.adrs(WOTS_ENC), &mut ());
    h.update(message, &mut ());
    (0..super::MAX_ENCODING_ATTEMPTS).find_map(|c| {
        let mut hc = h.clone();
        hc.update(&(c as u32).to_be_bytes(), &mut ());
        codeword(&truncate(hc.finalize(&mut ()))).map(|x| (c as u32, x))
    })
}

/// The leaf a claimed one-time signature recovers, or `None` if the counter is inadmissible.
pub fn recover_leaf(pk_seed: &Digest, key: &OtsKey, message: &Digest, c: u32, sig: &[Digest; V], t: &mut impl KeccakTrace) -> Option<Digest> {
    let x = encode(pk_seed, key, message, c, t)?;
    let ends: [Digest; V] = core::array::from_fn(|i| {
        let start = x[i] as usize;
        chain(pk_seed, key, i, start, CHAIN_LEN - 1 - start, sig[i], t)
    });
    Some(leaf_hash(pk_seed, key, &ends, t))
}

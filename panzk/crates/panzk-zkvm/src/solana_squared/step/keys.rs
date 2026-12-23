// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one-time keys of an account of a step ledger. The browser wallet (`dreggference/web/wallet-ext/wallet-wasm`) signs by this file too.
//!
//! **One message a key.** The key of a nonce that signs a second message shows about half of the secrets it had left, and a third or a
//! fourth lets others sign in its name. Whoever signs keeps count.

use dsig_field::rng::XofRng;

use super::{KEY_DEPTH, Root, ZERO, h};

/// The one-time keys of an account.
#[derive(Clone)]
pub struct Keys {
    seed: [u8; 32],
    /// The tree over the one-time keys, level by level.
    levels: Vec<Vec<Root>>,
}

impl Drop for Keys {
    fn drop(&mut self) {
        self.seed.fill(0);
        std::hint::black_box(&self.seed);
    }
}

/// A one-time signature: for each bit of the message the preimage of one hash of a pair and the other
/// hash, then the siblings of the one-time key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub pairs: Vec<(Root, Root)>,
    pub path: Vec<Root>,
}

impl Signature {
    /// Lean `openKey`: the one-time key that the pairs open to on the bits of `m`.
    pub(super) fn one_time_key(&self, m: &Root) -> Root {
        (0..256).zip(&self.pairs).fold(ZERO, |acc, (i, (x, y))| {
            let x = h(*x, ZERO);
            if bit(m, i) { h(h(acc, *y), x) } else { h(h(acc, x), *y) }
        })
    }

    /// `count ‖ (preimage ‖ other hash)* ‖ count ‖ sibling*`, the counts of four bytes and the words little-endian: how an action carries it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let words = |l: &[Root]| l.iter().flatten().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let pairs: Vec<Root> = self.pairs.iter().flat_map(|(x, y)| [*x, *y]).collect();
        [&(self.pairs.len() as u32).to_le_bytes()[..], &words(&pairs), &(self.path.len() as u32).to_le_bytes(), &words(&self.path)].concat()
    }

    /// Back, for one of the only shape there is.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        const PAIRS: usize = 256;
        let (count, b) = b.split_first_chunk::<4>()?;
        let (pairs, b) = b.split_at_checked(64 * PAIRS)?;
        let (depth, path) = b.split_first_chunk::<4>()?;
        if (u32::from_le_bytes(*count), u32::from_le_bytes(*depth), path.len()) != (PAIRS as u32, KEY_DEPTH as u32, 32 * KEY_DEPTH) {
            return None;
        }
        let roots = |b: &[u8]| -> Vec<Root> { b.as_chunks::<32>().0.iter().map(|r| std::array::from_fn(|i| u64::from_le_bytes(*r[8 * i..].first_chunk().expect("8 bytes")))).collect() };
        Some(Signature { pairs: roots(pairs).as_chunks::<2>().0.iter().map(|p| (p[0], p[1])).collect(), path: roots(path) })
    }
}

fn bit(m: &Root, i: usize) -> bool {
    m[i / 64] >> (i % 64) & 1 == 1
}

impl Keys {
    pub fn new(seed: [u8; 32]) -> Self {
        let mut keys = Keys { seed, levels: Vec::new() };
        let mut level: Vec<Root> = (0..1 << KEY_DEPTH)
            .map(|n| {
                keys.secrets(n).chunks_exact(2).fold(ZERO, |acc, s| h(h(acc, h(s[0], ZERO)), h(s[1], ZERO)))
            })
            .collect();
        while level.len() > 1 {
            let next = level.chunks_exact(2).map(|c| h(c[0], c[1])).collect();
            keys.levels.push(std::mem::replace(&mut level, next));
        }
        keys.levels.push(level);
        keys
    }

    /// The 512 secrets of one-time key `n`, two a bit.
    fn secrets(&self, n: u64) -> Vec<Root> {
        let mut rng = XofRng::bound(self.seed, b"solana-squared/one-time-key/v1", &[&n.to_le_bytes()], &[]);
        (0..512).map(|_| std::array::from_fn(|_| rng.next_u64())).collect()
    }

    /// The account's verifier key.
    pub fn vk(&self) -> Root {
        self.levels[KEY_DEPTH][0]
    }

    /// Sign `m` with key `nonce`; `None` once the keys are used up.
    pub fn sign(&self, nonce: u64, m: &Root) -> Option<Signature> {
        if nonce >> KEY_DEPTH != 0 {
            return None;
        }
        let secrets = self.secrets(nonce);
        let pairs = (0..256)
            .map(|i| {
                let b = bit(m, i) as usize;
                (secrets[2 * i + b], h(secrets[2 * i + 1 - b], ZERO))
            })
            .collect();
        Some(Signature { pairs, path: (0..KEY_DEPTH).map(|l| self.levels[l][(nonce as usize >> l) ^ 1]).collect() })
    }
}

/// Lean `SigOk`.
pub fn sig_ok(vk: &Root, nonce: u64, m: &Root, s: &Signature) -> bool {
    if s.pairs.len() != 256 || s.path.len() != KEY_DEPTH || nonce >> KEY_DEPTH != 0 {
        return false;
    }
    s.path.iter().enumerate().fold(s.one_time_key(m), |v, (l, sib)| if nonce >> l & 1 == 1 { h(*sib, v) } else { h(v, *sib) }) == *vk
}

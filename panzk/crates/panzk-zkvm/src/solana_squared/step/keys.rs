// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one-time keys of an account of a step ledger. The browser wallet (`dreggference/web/wallet-ext/wallet-wasm`) signs by this file too.
//!
//! A one-time key is the digest of the ends of [`SIG_CHAINS`] hash chains of three steps. A signature shows one value of each chain: the
//! one as many steps from the chain's start as a base-four digit of the message, which is the digest signed hashed with a salt the signer
//! looks for until the digits add up to [`SIG_SUM`] (Lean `SigOk`).
//!
//! **One message a key.** Anybody can walk a value on towards its chain's end and nobody back. The digits of every signed message add up
//! to one number, so another message has a smaller digit on some chain, and only the key's holder has the value there (Lean `sig_once`).
//! The key of a nonce that signs a second message shows those values, and with a few more others sign in its name. Whoever signs keeps count.

use dsig_field::rng::XofRng;
use dsig_solana_wire::ledger_run::{SIG_CHAINS, SIG_SUM, chain_from, digit_sum, open_chain, salted, walk};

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

/// A one-time signature (Lean `Sig`): the salt that makes the digits of the message add up to [`SIG_SUM`], of each chain of the one-time
/// key the value as many steps from its start as the chain's digit, then the siblings of the one-time key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub salt: u64,
    pub shown: Vec<Root>,
    pub path: Vec<Root>,
}

impl Signature {
    /// Lean `chain` of `ends`: the one-time key that the values shown open to on the digits of `m` with the salt.
    pub(super) fn one_time_key(&self, m: &Root) -> Root {
        let (mut m, mut acc) = (salted(m, self.salt), ZERO);
        self.shown.iter().for_each(|x| {
            open_chain(&mut m, &mut acc, x);
        });
        acc
    }

    /// `salt ‖ count ‖ value* ‖ count ‖ sibling*`, the salt of eight bytes, the counts of four, and the words little-endian: how an action
    /// carries it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let words = |l: &[Root]| l.iter().flatten().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        [&self.salt.to_le_bytes()[..], &(self.shown.len() as u32).to_le_bytes(), &words(&self.shown), &(self.path.len() as u32).to_le_bytes(), &words(&self.path)].concat()
    }

    /// Back, for one of the only shape there is.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (salt, b) = b.split_first_chunk::<8>()?;
        let (count, b) = b.split_first_chunk::<4>()?;
        let (shown, b) = b.split_at_checked(32 * SIG_CHAINS)?;
        let (depth, path) = b.split_first_chunk::<4>()?;
        if (u32::from_le_bytes(*count), u32::from_le_bytes(*depth), path.len()) != (SIG_CHAINS as u32, KEY_DEPTH as u32, 32 * KEY_DEPTH) {
            return None;
        }
        let roots = |b: &[u8]| -> Vec<Root> { b.as_chunks::<32>().0.iter().map(|r| std::array::from_fn(|i| u64::from_le_bytes(*r[8 * i..].first_chunk().expect("8 bytes")))).collect() };
        Some(Signature { salt: u64::from_le_bytes(*salt), shown: roots(shown), path: roots(path) })
    }
}

/// The digit of chain `j`.
pub(super) fn digit(m: &Root, j: usize) -> u64 {
    m[j / 32] >> (2 * (j % 32)) & 3
}

impl Keys {
    pub fn new(seed: [u8; 32]) -> Self {
        let mut keys = Keys { seed, levels: Vec::new() };
        let mut level: Vec<Root> = (0..1 << KEY_DEPTH).map(|n| chain_from(ZERO, &keys.secrets(n).map(|s| walk(s, 3)))).collect();
        while level.len() > 1 {
            let next = level.chunks_exact(2).map(|c| h(c[0], c[1])).collect();
            keys.levels.push(std::mem::replace(&mut level, next));
        }
        keys.levels.push(level);
        keys
    }

    /// The starts of the chains of one-time key `n`.
    fn secrets(&self, n: u64) -> [Root; SIG_CHAINS] {
        let mut rng = XofRng::bound(self.seed, b"solana-squared/one-time-key/v2", &[&n.to_le_bytes()], &[]);
        std::array::from_fn(|_| std::array::from_fn(|_| rng.next_u64()))
    }

    /// The account's verifier key.
    pub fn vk(&self) -> Root {
        self.levels[KEY_DEPTH][0]
    }

    /// Sign `m` with key `nonce`; `None` once the keys are used up. The salt is the first whose digits have the sum: about eight
    /// thousand hashes on average.
    pub fn sign(&self, nonce: u64, m: &Root) -> Option<Signature> {
        if nonce >> KEY_DEPTH != 0 {
            return None;
        }
        let salt = (0..).find(|salt| digit_sum(&salted(m, *salt)) == SIG_SUM)?;
        Some(self.show(nonce, m, salt))
    }

    /// The values of key `nonce`'s chains at the digits of `m` with `salt`, whatever those add up to.
    pub(super) fn show(&self, nonce: u64, m: &Root, salt: u64) -> Signature {
        let d = salted(m, salt);
        let shown = self.secrets(nonce).iter().enumerate().map(|(j, s)| walk(*s, digit(&d, j))).collect();
        Signature { salt, shown, path: (0..KEY_DEPTH).map(|l| self.levels[l][(nonce as usize >> l) ^ 1]).collect() }
    }
}

/// Lean `SigOk`.
pub fn sig_ok(vk: &Root, nonce: u64, m: &Root, s: &Signature) -> bool {
    if s.shown.len() != SIG_CHAINS || s.path.len() != KEY_DEPTH || nonce >> KEY_DEPTH != 0 || digit_sum(&salted(m, s.salt)) != SIG_SUM {
        return false;
    }
    s.path.iter().enumerate().fold(s.one_time_key(m), |v, (l, sib)| if nonce >> l & 1 == 1 { h(*sib, v) } else { h(v, *sib) }) == *vk
}

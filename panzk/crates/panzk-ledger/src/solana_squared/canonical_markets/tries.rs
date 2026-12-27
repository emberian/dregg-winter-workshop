// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tries, accounts and headers of Ethereum as its nodes keep them, made here or recorded, and the proofs that `eth_getProof` gives of them. Only a test makes a chain.
//!
//! It needs one hash, so the simulator of `panzk-unimodular-clearing` includes this file.

use std::collections::{BTreeMap, HashMap};

use dsig_field::keccak::keccak256;

pub type Word = [u8; 32];

pub fn keccak(b: &[u8]) -> Word {
    keccak256(b)
}

// --- RLP ---

fn head(short: u8, n: usize) -> Vec<u8> {
    if n < 56 {
        return vec![short + n as u8];
    }
    let l: Vec<u8> = n.to_be_bytes().into_iter().skip_while(|b| *b == 0).collect();
    [vec![short + 55 + l.len() as u8], l].concat()
}

pub fn string(b: &[u8]) -> Vec<u8> {
    if let [x @ 0..=127] = b { vec![*x] } else { [head(0x80, b.len()), b.to_vec()].concat() }
}

pub fn list(items: &[Vec<u8>]) -> Vec<u8> {
    let body = items.concat();
    [head(0xc0, body.len()), body].concat()
}

/// A number without its leading zeros.
pub fn integer(n: &[u8]) -> Vec<u8> {
    string(&n[n.iter().take_while(|b| **b == 0).count()..])
}

/// What begins at `b`: whether it is a list, what is in it, and how long it is.
fn item(b: &[u8]) -> (bool, &[u8], usize) {
    let long = |n: usize| b[1..=n].iter().fold(0, |x, y| x << 8 | usize::from(*y));
    let (is_list, at, n) = match b[0] {
        0..=0x7f => return (false, &b[..1], 1),
        t @ 0x80..=0xb7 => (false, 1, usize::from(t) - 0x80),
        t @ 0xb8..=0xbf => (false, usize::from(t) - 0xb6, long(usize::from(t) - 0xb7)),
        t @ 0xc0..=0xf7 => (true, 1, usize::from(t) - 0xc0),
        t => (true, usize::from(t) - 0xf6, long(usize::from(t) - 0xf7)),
    };
    (is_list, &b[at..at + n], at + n)
}

/// The items of the list `b`, each with its header.
pub fn items(b: &[u8]) -> Vec<&[u8]> {
    let (mut body, mut out) = (item(b).1, vec![]);
    while !body.is_empty() {
        let (one, rest) = body.split_at(item(body).2);
        out.push(one);
        body = rest;
    }
    out
}

/// The bytes of the string `b`.
pub fn text(b: &[u8]) -> &[u8] {
    item(b).1
}

// --- Tries ---

fn nibbles(key: &Word) -> Vec<u8> {
    key.iter().flat_map(|b| [b >> 4, b & 15]).collect()
}

/// A part of a path, as a leaf (`last`) or an extension has it.
fn compact(path: &[u8], last: bool) -> Vec<u8> {
    let flag = 2 * u8::from(last) + (path.len() % 2) as u8;
    let all: Vec<u8> = if path.len() % 2 == 1 { [&[flag], path].concat() } else { [&[flag, 0], path].concat() };
    all.chunks(2).map(|p| p[0] << 4 | p[1]).collect()
}

/// Nodes of tries by their hashes.
#[derive(Clone, Debug, Default)]
pub struct Tries(HashMap<Word, Vec<u8>>);

impl Tries {
    /// Take in nodes that are one after another, as a recorded block has them.
    pub fn take(&mut self, mut nodes: &[u8]) {
        while !nodes.is_empty() {
            let (one, rest) = nodes.split_at(item(nodes).2);
            self.0.insert(keccak(one), one.to_vec());
            nodes = rest;
        }
    }

    /// The trie of `entries`, by the hashes of their keys: its root.
    fn make(&mut self, entries: &BTreeMap<Word, Vec<u8>>) -> Word {
        let all: Vec<(Vec<u8>, &[u8])> = entries.iter().map(|(k, v)| (nibbles(k), &v[..])).collect();
        let root = if all.is_empty() { string(&[]) } else { self.node(&all, 0) };
        let hash = keccak(&root);
        self.0.insert(hash, root);
        hash
    }

    /// The node over `l`, whose keys are the same before `at`.
    fn node(&mut self, l: &[(Vec<u8>, &[u8])], at: usize) -> Vec<u8> {
        let (first, last) = (&l[0].0, &l[l.len() - 1].0);
        if l.len() == 1 {
            return list(&[string(&compact(&first[at..], true)), string(l[0].1)]);
        }
        let same = first[at..].iter().zip(&last[at..]).take_while(|(a, b)| a == b).count();
        if same != 0 {
            let below = self.below(l, at + same);
            return list(&[string(&compact(&first[at..at + same], false)), below]);
        }
        let mut all: Vec<Vec<u8>> = (0..16u8).map(|n| {
            let part: Vec<_> = l.iter().filter(|e| e.0[at] == n).cloned().collect();
            if part.is_empty() { string(&[]) } else { self.below(&part, at + 1) }
        }).collect();
        all.push(string(&[]));
        list(&all)
    }

    /// A node inside another: itself where it is short, and else its hash.
    fn below(&mut self, l: &[(Vec<u8>, &[u8])], at: usize) -> Vec<u8> {
        let n = self.node(l, at);
        if n.len() < 32 {
            return n;
        }
        let hash = keccak(&n);
        self.0.insert(hash, n);
        string(&hash)
    }

    /// The nodes from `root` to what is under the hash `key`, as `eth_getProof` has them, and the value there. `None` where a node is not known, or nothing is there.
    pub fn proof(&self, root: &Word, key: &Word) -> Option<(Vec<Vec<u8>>, Vec<u8>)> {
        let (path, mut at) = (nibbles(key), 0);
        let mut node = self.0.get(root)?.clone();
        let mut proof = vec![node.clone()];
        loop {
            let l = items(&node);
            let next = if l.len() == 17 {
                at += 1;
                l[usize::from(path[at - 1])].to_vec()
            } else {
                let part = text(l[0]);
                if part[0] >> 5 == 1 {
                    return Some((proof, text(l[1]).to_vec()));
                }
                at += 2 * part.len() - 2 + usize::from(part[0] >> 4);
                l[1].to_vec()
            };
            node = match item(&next) {
                (true, ..) => next,
                (false, h, _) => {
                    let n = self.0.get(h)?.clone();
                    proof.push(n.clone());
                    n
                }
            };
        }
    }

    /// The proofs of `eth_getProof` of the word at `slot` of `account` under the state root `state`: the account's nodes and the word's.
    pub fn word(&self, state: &Word, account: &[u8; 20], slot: &Word) -> Option<[Vec<Vec<u8>>; 2]> {
        let (above, leaf) = self.proof(state, &keccak(account))?;
        let root: Word = text(items(&leaf)[2]).try_into().ok()?;
        let (storage, _) = self.proof(&root, &keccak(slot))?;
        Some([above, storage])
    }

    /// The same of a word that is there or not: where nothing is at `slot`, the storage's nodes end where its path leaves them.
    pub fn opening(&self, state: &Word, account: &[u8; 20], slot: &Word) -> Option<[Vec<Vec<u8>>; 2]> {
        let (above, leaf) = self.proof(state, &keccak(account))?;
        let path = nibbles(&keccak(slot));
        let (mut at, mut next, mut storage) = (0, items(&leaf)[2].to_vec(), vec![]);
        loop {
            // A node under 32 bytes is in the one above it.
            let node = match item(&next) {
                (true, ..) => next,
                (false, [], _) => return Some([above, storage]),
                (false, h, _) => {
                    let n = self.0.get(h)?.clone();
                    storage.push(n.clone());
                    n
                }
            };
            let l = items(&node);
            next = if l.len() == 17 {
                at += 1;
                l[usize::from(path[at - 1])].to_vec()
            } else {
                let part = text(l[0]);
                let odd = part[0] >> 4 & 1 == 1;
                let of: Vec<u8> = odd.then_some(part[0] & 15).into_iter().chain(part[1..].iter().flat_map(|b| [b >> 4, b & 15])).collect();
                if part[0] >> 5 == 1 || !path[at..].starts_with(&of) {
                    return Some([above, storage]);
                }
                at += of.len();
                l[1].to_vec()
            };
        }
    }
}

// --- Ethereum ---

/// Blocks in a row, each with the storage words that a test gives it.
#[derive(Clone, Debug, Default)]
pub struct Ethereum {
    pub tries: Tries,
    /// The headers, the last block's first.
    pub headers: Vec<Vec<u8>>,
    /// By number.
    pub states: BTreeMap<u64, Word>,
}

impl Ethereum {
    /// The next block, of number `number`, after which each account has these words. Beside them the state has eight more accounts, so that its trie has branches.
    pub fn block(&mut self, number: u64, words: &[([u8; 20], Word, Word)]) {
        let mut storages: BTreeMap<[u8; 20], BTreeMap<Word, Vec<u8>>> = (1..9u8).map(|i| ([i; 20], BTreeMap::new())).collect();
        for (account, slot, word) in words {
            let there = storages.entry(*account).or_default();
            // Two more slots, for branches there.
            [[0xa1; 32], [0xa2; 32]].iter().for_each(|s| drop(there.insert(keccak(s), integer(&[7]))));
            there.insert(keccak(slot), integer(word));
        }
        let accounts = storages.iter().map(|(a, s)| {
            let root = self.tries.make(s);
            (keccak(a), list(&[integer(&[1]), integer(&[2]), string(&root), string(&keccak(b"code"))]))
        }).collect();
        let state = self.tries.make(&accounts);
        let parent = self.headers.first().map_or([0; 32], |h| keccak(h));
        let n = |x: u64| integer(&x.to_be_bytes());
        let zero = || string(&[0; 32]);
        self.headers.insert(0, list(&[
            string(&parent), zero(), string(&[0; 20]), string(&state), zero(), zero(), string(&[0; 256]), n(0), n(number), n(60_000_000), n(1), n(12 * number), string(b"made up"), zero(), string(&[0; 8]),
            n(1_000_000_000), zero(), n(0), n(0), zero(), zero(),
        ]));
        self.states.insert(number, state);
    }
}

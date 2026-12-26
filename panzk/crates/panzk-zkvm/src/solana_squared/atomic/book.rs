// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an instance records for others, for good: an account whose commitment is the root of a dictionary.
//!
//! A key's 256 bits are its path, so one root has one value for a key, whoever made the root (Lean `CrossInstanceAtomicCommit.Dict.one_value`). An entry is
//! written once ([`Path::write`]), and none is ever changed or removed. An instance has one such account: it is at the address of its key and of the empty
//! dictionary ([`address`]), and it moves by [`super::BookLeg`] alone.

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use dsig_solana_wire::ledger_run::home_of;

use super::super::certified::Weights;
use super::super::step::{Root, ZERO, h, short};
use super::super::{Account, Digest, step};
use crate::bushel_host::digest50;

const LEVELS: usize = 256;

pub(super) fn bytes(x: &Root) -> [u8; 32] {
    dsig_solana_wire::ledger_run::bytes(x)
}

/// The nodes over nothing, by their depth.
fn empties() -> &'static [Root; LEVELS + 1] {
    static E: OnceLock<[Root; LEVELS + 1]> = OnceLock::new();
    E.get_or_init(|| {
        let mut e = [ZERO; LEVELS + 1];
        (0..LEVELS).rev().for_each(|d| e[d] = h(e[d + 1], e[d + 1]));
        e
    })
}

fn right(key: &Root, depth: usize) -> bool {
    key[depth / 64] >> (depth % 64) & 1 == 1
}

fn leaf(key: &Root, value: &[u8]) -> Root {
    short(&digest50(b"solana-squared.book-entry/v1", &[&bytes(key), value]))
}

/// The root of a dictionary without entries.
pub fn empty() -> Root {
    empties()[0]
}

/// The nodes beside a key's path, those over nothing left out.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Path {
    /// Bit `d`: the node beside the path at depth `d + 1` is in `beside`.
    pub there: [u64; 4],
    pub beside: Vec<Root>,
}

impl Path {
    /// The root of the dictionary that has `value` for `key`, or nothing for it. `None` where this is no path.
    pub fn root(&self, key: &Root, value: Option<&[u8]>) -> Option<Root> {
        let mut left = self.beside.iter().rev();
        let mut x = value.map_or(ZERO, |v| leaf(key, v));
        for d in (0..LEVELS).rev() {
            let s = if right(&self.there, d) { *left.next()? } else { empties()[d + 1] };
            x = if right(key, d) { h(s, x) } else { h(x, s) };
        }
        left.next().is_none().then_some(x)
    }

    /// The root after `value` is written for `key`, which `root` has nothing for.
    pub fn write(&self, root: &Root, key: &Root, value: &[u8]) -> Option<Root> {
        (self.root(key, None)? == *root).then(|| self.root(key, Some(value)))?
    }
}

type Link = Option<Arc<Node>>;

#[derive(Debug)]
struct Node {
    hash: Root,
    children: [Link; 2],
}

fn digest(node: &Link, depth: usize) -> Root {
    node.as_ref().map_or_else(|| empties()[depth], |n| n.hash)
}

/// Copy only the path to the changed leaf. An absent link means an entirely
/// empty subtree, even when a present leaf happens to hash to zero.
fn replace(root: &Link, key: &Root, hash: Option<Root>) -> Link {
    let mut beside = [None; LEVELS];
    let mut at = root.as_deref();
    for (d, other) in beside.iter_mut().enumerate() {
        let Some(node) = at else { break };
        let side = right(key, d) as usize;
        *other = node.children[side ^ 1].as_ref();
        at = node.children[side].as_deref();
    }
    let mut link = hash.map(|hash| Arc::new(Node { hash, children: [None, None] }));
    for (d, other) in beside.into_iter().enumerate().rev() {
        if link.is_none() && other.is_none() {
            continue;
        }
        let sibling = other.cloned();
        let children = if right(key, d) { [sibling, link] } else { [link, sibling] };
        let hash = h(digest(&children[0], d + 1), digest(&children[1], d + 1));
        link = Some(Arc::new(Node { hash, children }));
    }
    link
}

/// Entries in key order, with a persistent index of the hashes for openings.
#[derive(Clone, Debug, Default)]
pub struct Book {
    entries: BTreeMap<Root, Vec<u8>>,
    root: Link,
}

impl Book {
    pub fn get(&self, key: &Root) -> Option<&[u8]> {
        self.entries.get(key).map(Vec::as_slice)
    }

    /// Whether it was free.
    pub fn write(&mut self, key: Root, value: Vec<u8>) -> bool {
        let std::collections::btree_map::Entry::Vacant(slot) = self.entries.entry(key) else { return false };
        self.root = replace(&self.root, &key, Some(leaf(&key, &value)));
        slot.insert(value);
        true
    }

    pub fn root(&self) -> Root {
        digest(&self.root, 0)
    }

    pub fn path(&self, key: &Root) -> Path {
        let mut path = Path::default();
        let mut at = self.root.as_deref();
        for d in 0..LEVELS {
            let Some(node) = at else { break };
            let side = right(key, d) as usize;
            if let Some(other) = &node.children[side ^ 1] {
                path.there[d / 64] |= 1 << (d % 64);
                path.beside.push(other.hash);
            }
            at = node.children[side].as_deref();
        }
        path
    }
}

// The original partitioning implementation, independent of the cached nodes.
#[cfg(test)]
impl Book {
    // Exercise pruning without exposing deletion on the write-once ledger.
    fn remove(&mut self, key: &Root) {
        if self.entries.remove(key).is_some() {
            self.root = replace(&self.root, key, None);
        }
    }

    fn node(at: &[(&Root, &Vec<u8>)], depth: usize) -> Root {
        match at {
            [] => empties()[depth],
            [(k, v)] if depth == LEVELS => leaf(k, v),
            _ => {
                let (r, l): (Vec<_>, Vec<_>) = at.iter().partition(|e| right(e.0, depth));
                h(Self::node(&l, depth + 1), Self::node(&r, depth + 1))
            }
        }
    }

    fn oracle_root(&self) -> Root {
        Self::node(&self.entries.iter().collect::<Vec<_>>(), 0)
    }

    fn oracle_path(&self, key: &Root) -> Path {
        let (mut p, mut on) = (Path::default(), self.entries.iter().collect::<Vec<_>>());
        for d in 0..LEVELS {
            let (same, other): (Vec<_>, Vec<_>) = on.into_iter().partition(|e| right(e.0, d) == right(key, d));
            if !other.is_empty() {
                p.there[d / 64] |= 1 << (d % 64);
                p.beside.push(Self::node(&other, d + 1));
            }
            on = same;
        }
        p
    }
}

#[test]
fn atomic_trie_matches_partitioned_book() {
    // Split at the first bit and at the final five, including neighbours
    // which first differ at bit 255. Probe empty branches in every other limb.
    let keys: Vec<_> = (0..64u64).map(|i| [i & 1, 0, 0, (i >> 1) << 59]).collect();
    let check = |book: &Book| {
        assert_eq!(book.root(), book.oracle_root());
        for k in keys.iter().chain(&[[2, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1]]) {
            let path = book.path(k);
            assert_eq!(path, book.oracle_path(k), "key {k:?}");
            assert_eq!(path.root(k, book.get(k)), Some(book.root()));
        }
    };
    let mut book = Book::default();
    check(&book);
    for (i, &key) in keys.iter().enumerate() {
        let before = book.clone();
        let value = vec![i as u8; i];
        let expected = before.path(&key).write(&before.root(), &key, &value);
        assert!(book.write(key, value));
        assert_eq!(Some(book.root()), expected);
        assert!(!book.write(key, vec![99]));
        assert_eq!(book.get(&key).unwrap(), vec![i as u8; i]);
        assert_eq!(before.get(&key), None);
        if i > 0 {
            let side = (i & 1) ^ 1;
            let old = before.root.as_ref().unwrap().children[side].as_ref().unwrap();
            let kept = book.root.as_ref().unwrap().children[side].as_ref().unwrap();
            assert!(Arc::ptr_eq(old, kept));
        }
        check(&book);
    }
    let full = book.clone();
    for key in &keys {
        book.remove(key);
        assert_eq!(book.get(key), None);
        check(&book);
    }
    assert!(book.root.is_none());
    check(&full);

    // Make the compressed bitmap straddle every word boundary.
    assert!(book.write(ZERO, vec![]));
    for d in [63, 64, 127, 128, 191, 192] {
        let mut k = ZERO;
        k[d / 64] = 1 << (d % 64);
        assert!(book.write(k, vec![d as u8]));
        assert_eq!(book.path(&k), book.oracle_path(&k));
    }
    assert_eq!(book.path(&ZERO).beside.len(), 6);
    check(&book);
}

// --- What is in it ---

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    Commit,
    Fail,
}

/// Where an arbiter writes of a step (Lean `ArbiterPanel.Place`), by the view. Each is written once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    /// That it left every view below. From 1 on.
    Enter(u32),
    /// The outcome it is for.
    Prepare(u32),
    /// The outcome that enough arbiters prepared there.
    Accept(u32),
}

/// The outcome an arbiter accepted last, and the view in which it did.
pub type Lock = Option<(u32, Outcome)>;

/// What it writes there: at [`Place::Enter`] its lock, and an outcome elsewhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    Lock(Lock),
    Vote(Outcome),
}

/// An entry, and the slot of the arbiter's ledger in which it was written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    pub entry: Entry,
    pub slot: u64,
}

pub const RECORD_BYTES: usize = 13;

impl Record {
    pub fn to_bytes(&self) -> [u8; RECORD_BYTES] {
        let of = |o: Outcome| if o == Outcome::Commit { 1 } else { 2 };
        let (kind, view) = match self.entry {
            Entry::Vote(o) => (of(o), 0),
            Entry::Lock(None) => (3, 0),
            Entry::Lock(Some((v, o))) => (3 + of(o), v),
        };
        let mut b = [0; RECORD_BYTES];
        b[0] = kind;
        b[1..5].copy_from_slice(&view.to_le_bytes());
        b[5..].copy_from_slice(&self.slot.to_le_bytes());
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; RECORD_BYTES] = b.try_into().ok()?;
        let view = u32::from_le_bytes(b[1..5].try_into().ok()?);
        let entry = match b[0] {
            1 => Entry::Vote(Outcome::Commit),
            2 => Entry::Vote(Outcome::Fail),
            3 => Entry::Lock(None),
            4 => Entry::Lock(Some((view, Outcome::Commit))),
            5 => Entry::Lock(Some((view, Outcome::Fail))),
            _ => return None,
        };
        let r = Record { entry, slot: u64::from_le_bytes(b[5..].try_into().ok()?) };
        (r.to_bytes() == *b).then_some(r)
    }
}

/// Where the entry at `place` of the step named `step` is.
pub fn place_key(step: &Root, place: Place) -> Root {
    let (kind, view) = match place {
        Place::Enter(v) => (0u8, v),
        Place::Prepare(v) => (1, v),
        Place::Accept(v) => (2, v),
    };
    short(&digest50(b"solana-squared.book-place/v1", &[&bytes(step), &[kind], &view.to_le_bytes()]))
}

/// Where it is written how far the instance with `vault` was followed for `step`, the `n`-th time ([`super::BookMove::Follow`]).
pub fn reached_key(step: &Root, vault: &[u8; 32], n: u32) -> Root {
    short(&digest50(b"solana-squared.book-reached/v1", &[&bytes(step), vault, &n.to_le_bytes()]))
}

/// Where the table of stakes of `epoch` is, by which the instance's statements are certified.
pub fn table_key(epoch: u64) -> Root {
    short(&digest50(b"solana-squared.book-table/v1", &[&epoch.to_le_bytes()]))
}

pub fn table_value(t: &Weights) -> [u8; 32] {
    bytes(&short(&digest50(b"solana-squared.stake-table/v1", &[&t.to_bytes()])))
}

// --- The account ---

/// The key of such an account ([`super::super::evidence::VkDesc::Book`]).
pub fn key_digest() -> Digest {
    digest50(b"solana-squared.vk.book/v1", &[&bytes(&empty())])
}

/// The one address of an instance's book.
pub fn address() -> Root {
    home_of(&short(&key_digest()), None, &empty(), 0)
}

/// The root of the dictionary, if `a` is a book.
pub fn root_of(a: &Account) -> Option<Root> {
    let v = a.as_vk().filter(|v| v.vk == step::wide(&short(&key_digest())))?;
    step::narrow(&v.commitment)
}

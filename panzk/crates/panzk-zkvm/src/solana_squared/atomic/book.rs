// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an instance records for others, for good: an account whose commitment is the root of a dictionary.
//!
//! A key's 256 bits are its path, so one root has one value for a key, whoever made the root (Lean `CrossInstanceAtomicCommit.Dict.one_value`). An entry is
//! written once ([`Path::write`]), and none is ever changed or removed. An instance has one such account: it is at the address of its key and of the empty
//! dictionary ([`address`]), and it moves by [`super::BookLeg`] alone.

use std::collections::BTreeMap;
use std::sync::OnceLock;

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

/// The dictionary, as whoever writes in it has it.
#[derive(Clone, Debug, Default)]
pub struct Book(BTreeMap<Root, Vec<u8>>);

impl Book {
    pub fn get(&self, key: &Root) -> Option<&[u8]> {
        self.0.get(key).map(Vec::as_slice)
    }

    /// Whether it was free.
    pub fn write(&mut self, key: Root, value: Vec<u8>) -> bool {
        let free = !self.0.contains_key(&key);
        if free {
            self.0.insert(key, value);
        }
        free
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

    pub fn root(&self) -> Root {
        Self::node(&self.0.iter().collect::<Vec<_>>(), 0)
    }

    pub fn path(&self, key: &Root) -> Path {
        let (mut p, mut on) = (Path::default(), self.0.iter().collect::<Vec<_>>());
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

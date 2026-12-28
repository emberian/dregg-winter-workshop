// SPDX-License-Identifier: AGPL-3.0-or-later
//! The side of [`super`] that has memory: who reads a table, builds its tree and opens its accounts, and who follows the records that batches leave.

use alloc::{collections::BTreeMap, vec::Vec};

use super::{Blocks, Head, RECORD, Record, cell_at, no_accounts, placed, record};
use crate::ledger_run::{Dg, ZERO, bytes, compress};
use crate::places::{EMPTY, LEVELS, TREES, digit};

/// A key in the tree: its leaf and its cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Leaf {
    leaf: Dg,
    cell: u32,
}

/// The accounts of a ledger in their cells, and their tree.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Accounts {
    records: Vec<Record>,
    /// By the digits of their places, the first one first.
    places: BTreeMap<[u32; TREES], Leaf>,
}

impl Accounts {
    /// Read records in physical cell order, preserving every cell number. `None` where two are of one key.
    pub fn new(records: Vec<Record>) -> Option<Self> {
        let places: BTreeMap<_, _> = records.iter().zip(0..).map(|(r, cell)| { let (d, leaf) = digits(r); (d, Leaf { leaf, cell }) }).collect();
        (places.len() == records.len()).then_some(Accounts { records, places })
    }

    /// The records, by their cells.
    pub fn records(&self) -> &[Record] {
        &self.records
    }

    pub fn get(&self, key: &Dg) -> Option<&Record> {
        let at = self.places.get(&digits_of(&crate::places::place(key)))?;
        self.records.get(at.cell as usize)
    }

    /// The root of the accounts' tree.
    pub fn root(&self) -> Dg {
        self.node(&[0; TREES], 0, LEVELS)
    }

    /// The leaves whose digits before `q` are those of `d`, and whose digit `q` is `d`'s from its bit `l` on.
    fn under(&self, d: &[u32; TREES], q: usize, l: usize) -> impl DoubleEndedIterator<Item = (&[u32; TREES], &Leaf)> {
        let (mut lo, mut hi) = (*d, *d);
        if q < TREES {
            let low = ((1u64 << l) - 1) as u32;
            (lo[q], hi[q]) = (d[q] & !low, d[q] | low);
            lo[q + 1..].fill(0);
            hi[q + 1..].fill(u32::MAX);
        }
        self.places.range(lo..=hi)
    }

    /// The node over the leaves of [`Self::under`], `l` levels up in a tree by the digit `q`.
    fn node(&self, d: &[u32; TREES], q: usize, l: usize) -> Dg {
        if self.under(d, q, l).next().is_none() {
            return if l == LEVELS { no_accounts() } else { EMPTY[l] };
        }
        if l == 0 {
            return self.leaf(d, q + 1);
        }
        let (mut left, mut right) = (*d, *d);
        left[q] &= !(1 << (l - 1));
        right[q] |= 1 << (l - 1);
        compress(&self.node(&left, q, l - 1), &self.node(&right, q, l - 1))
    }

    /// The leaf that the keys with the digits of `d` before `q` are, one of them at least (Lean `cell`).
    fn leaf(&self, d: &[u32; TREES], q: usize) -> Dg {
        let mut l = self.under(d, q, LEVELS);
        match (l.next(), l.next()) {
            (Some((_, x)), None) => x.leaf,
            _ => compress(&ZERO, &self.node(d, q, LEVELS)),
        }
    }

    /// Siblings of each digit, innermost tree first and leaf first within each tree.
    fn paths(&self, d: &[u32; TREES]) -> (u8, Option<&Record>, Vec<Vec<Dg>>) {
        let (mut from, mut other, mut paths) = (0, None, Vec::new());
        for q in 0..TREES {
            paths.push((0..LEVELS).map(|l| {
                let mut e = *d;
                e[q] ^= 1 << l;
                self.node(&e, q, l)
            }).collect());
            let mut others = self.under(d, q + 1, LEVELS).filter(|x| x.0 != d);
            match (others.next(), others.next()) {
                (None, _) => break,
                (Some((_, x)), None) if from == 0 && !self.places.contains_key(d) => (from, other) = (q as u8 + 1, self.records.get(x.cell as usize)),
                _ => {}
            }
        }
        paths.reverse();
        (from, other, paths)
    }

    /// Uncompressed paths of an existing account, in the order consumed by
    /// `places::found`. The escape page needs the empty siblings too.
    pub fn siblings(&self, key: &Dg) -> Option<Vec<Vec<Dg>>> {
        let d = digits_of(&crate::places::place(key));
        self.places.contains_key(&d).then(|| self.paths(&d).2)
    }

    /// Compress each tree with a mask indicating its nonempty siblings.
    pub(super) fn place(&self, d: &[u32; TREES]) -> (u8, u8, Option<&Record>, Vec<u8>) {
        let (from, other, paths) = self.paths(d);
        let mut out = Vec::new();
        for tree in &paths {
            let start = out.len();
            out.extend(0u32.to_le_bytes());
            let mut which = 0u32;
            for (l, s) in tree.iter().enumerate() {
                if *s != EMPTY[l] {
                    which |= 1 << l;
                    out.extend(bytes(s));
                }
            }
            out[start..start + 4].copy_from_slice(&which.to_le_bytes());
        }
        (paths.len() as u8, from, other, out)
    }

    /// The record of `key` opened under the accounts' root: in how many trees it is, and the siblings of each tree, the last tree's first: which are not an empty tree's (four bytes, a bit each
    /// from the leaf up) and those, as the ledger's openings have them ([`crate::ledger_run`]).
    pub fn opening(&self, key: &Dg) -> Option<(u8, Vec<u8>)> {
        let d = digits_of(&crate::places::place(key));
        self.places.contains_key(&d).then(|| self.place(&d)).map(|(trees, _, _, paths)| (trees, paths))
    }

    /// Put a record that a batch left: its cell, which a key keeps once it has one and which for a new key is the next free one, and whether the key is new to the tree.
    /// The cell is what the vault is told beside each entry, new or not, and the vault refuses any other.
    pub fn write(&mut self, r: &Record) -> (u32, bool) {
        let (d, leaf) = digits(r);
        let (cell, new) = self.places.get(&d).map_or((self.records.len() as u32, true), |x| (x.cell, false));
        self.places.insert(d, Leaf { leaf, cell });
        match self.records.get_mut(cell as usize) {
            Some(x) => *x = *r,
            None => self.records.push(*r),
        }
        (cell, new)
    }

    /// Assign the first cells in increasing place order, digit zero first, as in Lean `Keep.rank`.
    /// After loading, updates retain these cell numbers. A repeated key is refused.
    pub fn first(mut records: Vec<Record>) -> Option<Self> {
        records.sort_by_cached_key(|r| digits_of(&crate::places::place(&r[0])));
        Accounts::new(records)
    }
}

pub(super) fn digits_of(place: &Dg) -> [u32; TREES] {
    core::array::from_fn(|q| digit(place, q) as u32)
}

pub(super) fn digits(r: &Record) -> ([u32; TREES], Dg) {
    let [at, leaf] = placed(r);
    (digits_of(&at), leaf)
}

/// What a vault keeps, read from its table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kept {
    pub accounts: Accounts,
    pub blocks: Blocks,
}

impl Kept {
    /// Of the data of the table's accounts, in their order, and the root of the vault (the four words of the ledger's root as 32 bytes, [`crate::ledger_run::bytes`]). `None` where that is no
    /// table, one not loaded, one that is cut short, one where a key has two cells, or one whose records and blocks are not of that root: then the table is not the vault's.
    pub fn read(table: &[&[u8]], root: &[u8; 32]) -> Option<Self> {
        let head = Head::read(table.first()?).filter(|h| h.loaded == 1 && h.number == 0)?;
        let cell = |i: u32| {
            let (n, at) = cell_at(i);
            let b = table.get(n as usize)?;
            (Head::read(b)?.number == n.into()).then_some(())?;
            Some(record(b.get(at..at + RECORD)?.first_chunk()?))
        };
        let records = (0..u32::try_from(head.used).ok()?).map(cell).collect::<Option<_>>()?;
        let kept = Kept { accounts: Accounts::new(records)?, blocks: head.blocks };
        (bytes(&kept.root()) == *root).then_some(kept)
    }

    /// The root of the ledger that has these accounts.
    pub fn root(&self) -> Dg {
        self.blocks.root(&self.accounts.root())
    }
}

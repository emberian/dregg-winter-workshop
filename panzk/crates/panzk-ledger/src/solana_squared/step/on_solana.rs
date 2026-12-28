// SPDX-License-Identifier: AGPL-3.0-or-later
//! Net writes and account recovery for one ledger (Lean `OnSolanaJoint`).
//! A span contributes the last value of each changed record and a bit saying
//! whether the record was absent at the start. Its witness opens each change
//! in the tree left by the previous one. The four header blocks and those
//! writes determine the records field of the joint settlement opening.
//!
//! A recovered table contains only the roots of the registry and transaction
//! set. [`Recovered`] can open accounts but cannot be used to start a batch.

#[cfg(unix)]
#[path = "on_solana_store.rs"]
pub mod cut_store;

use dsig_solana_wire::kept::{BLOCKS, Blocks, Kept, RECORD, Record, record_bytes};
use dsig_solana_wire::keccak::host_keccak256;
use dsig_solana_wire::places::{TREES, digit, place};

use super::tree::Way;
use super::settle::Opening;
use super::{Account, Ledger, Root, StepError, encoding::account_in, record};

/// One account that a span left: its last record, and whether it was not there before.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub new: bool,
    pub record: Record,
    /// What the key had under the first root; nothing for a new one.
    pub old: Option<Record>,
    /// The key's place in its ledger's accounts' tree as the entries before it leave that tree: what the proof climbs.
    way: Way,
}

impl Entry {
    pub fn key(&self) -> &Root {
        &self.record[0]
    }

    /// The byte beside the record in [`kept_bytes`].
    pub fn flag(&self) -> u8 {
        u8::from(self.new)
    }

    /// Append the private tree path to a word arena. Return its absolute
    /// cell index for the second word of the loop's witness pair. The
    /// first word (old record pointer) is supplied separately by the caller.
    pub fn append_way(&self, arena: &mut Vec<u64>) -> u64 {
        arena.resize(arena.len().next_multiple_of(4), 0);
        let mut far = Vec::new();
        let mut refs = Vec::new();
        super::write_way(&self.way, &mut far, &mut refs);
        super::append_far(arena, &far, &refs)
    }

    /// The siblings of the key's place, tree by tree, the first digit's first.
    pub fn siblings(&self) -> &[Vec<Root>] {
        &self.way.trees
    }

    /// Where another key was alone at the place's leaf: the first tree that the two get, and that key's record.
    pub fn other(&self) -> Option<(usize, &[Root])> {
        self.way.other.as_ref().map(|(q, r)| (*q, r.as_slice()))
    }
}

/// The order of the entries of one ledger: places compared as their eight digits.
pub fn order(key: &Root) -> [u64; TREES] {
    let p = place(key);
    std::array::from_fn(|q| digit(&p, q))
}

impl Ledger {
    /// The root of the accounts' tree.
    pub fn accounts_root(&self) -> Root {
        self.acc.root()
    }

    /// The four blocks that the root is of beside the accounts' tree (Lean `accBlocks`, `topBlocks`).
    pub fn beside(&self) -> Blocks {
        Blocks { done: self.done.root(), registry: self.registry.root(), counts: [self.fees, self.inbox, 0, 0], sums: [self.vault, self.slot, self.bond_pool, 0] }
    }

    /// Net changes to this ledger in place order. A batch takes no
    /// account away.
    pub fn net_since(&self, before: &Ledger) -> Result<Vec<Entry>, StepError> {
        let mut keys = self.acc.changed(&before.acc);
        keys.sort_unstable_by_key(|k| order(k));
        let mut acc = before.acc.clone();
        let each = |key: &Root| {
            let a = self.acc.get(key).ok_or(StepError::Shape("a ledger that an account is gone from"))?;
            let rec = record(key, a).ok_or(StepError::Shape("an account"))?;
            let old = before.acc.get(key).map(|b| record(key, b).ok_or(StepError::Shape("an account"))).transpose()?;
            Ok(Entry { new: old.is_none(), record: rec, old, way: acc.put(*key, a.clone()) })
        };
        let all = keys.into_iter().map(each).collect::<Result<Vec<_>, StepError>>()?;
        if acc.root() != self.acc.root() {
            return Err(StepError::Shape("records that do not make the ledger"));
        }
        Ok(all)
    }

    /// Bootstrap orders all records from the empty tree.
    pub fn all_entries(&self) -> Result<Vec<Entry>, StepError> {
        self.net_since(&Ledger::default())
    }
}

/// A root-checked table, kept separate from the operator's mutable ledger.
pub struct Recovered {
    table: Kept,
    root: Root,
}

impl Recovered {
    /// Read ordered table accounts against the separately obtained vault root.
    pub fn read(shards: &[&[u8]], root: Root) -> Option<Self> {
        let table = Kept::read(shards, &dsig_solana_wire::ledger_run::bytes(&root))?;
        let ([_, _, 0, 0], [_, _, _, 0]) = (table.blocks.counts, table.blocks.sums) else { return None };
        table.accounts.records().iter().try_for_each(|r| account_in(r).map(drop))?;
        Some(Self { table, root })
    }

    pub fn root(&self) -> Root {
        self.root
    }

    pub fn get(&self, key: &Root) -> Option<Account> {
        let (actual, a) = account_in(self.table.accounts.get(key)?)?;
        (actual == *key).then_some(a)
    }

    pub fn open(&self, key: &Root) -> Option<Opening> {
        let account = self.get(key)?;
        let opening = Opening::from_records(&self.table.blocks, self.table.accounts.siblings(key)?);
        (opening.root(key, &account)? == self.root).then_some(opening)
    }

    /// The same frozen account page a full ledger would produce.
    pub fn escape(&self, key: &Root, by: u8) -> Option<Vec<u8>> {
        let b = &self.table.blocks;
        let state = [b.done, b.registry, [b.sums[0], b.counts[0], b.sums[1], b.sums[2]]];
        let way = Way { trees: self.open(key)?.siblings.into_iter().rev().collect(), other: None };
        let page = Ledger::opening_bytes(&state, self.table.accounts.get(key)?, &way);
        Some([&[by][..], &page].concat())
    }
}

/// What the vault hashes: the four blocks, the records one after another, then the byte of each ([`Entry::flag`]). `128 + 193 n` bytes, every record at a multiple of eight.
pub fn kept_bytes(beside: &Blocks, entries: &[Entry]) -> Vec<u8> {
    let mut out = Vec::with_capacity(BLOCKS + (RECORD + 1) * entries.len());
    out.extend(beside.to_bytes());
    entries.iter().for_each(|e| out.extend(record_bytes(&e.record)));
    out.extend(entries.iter().map(Entry::flag));
    out
}

/// The digest that the span's proof names and the vault compares (Lean `keptDigest`): Keccak-256 of [`kept_bytes`].
pub fn kept(beside: &Blocks, entries: &[Entry]) -> [u8; 32] {
    host_keccak256(&kept_bytes(beside, entries))
}

#[cfg(test)]
#[path = "on_solana_tests.rs"]
mod tests;

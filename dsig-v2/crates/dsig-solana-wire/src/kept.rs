// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a vault keeps of its ledger beside the root: what opens it (Lean `PanZk.Zkvm.SolanaSquaredBook.OnSolana`).
//!
//! A vault that keeps its accounts has a **table** in Solana's state: for every account of the settled ledger its record, one cell a key, and the four blocks that the ledger's root is of beside
//! the accounts' tree. Whoever reads the vault and the table ([`Kept::read`]) has the ledger's accounts, builds their tree, and opens any of them under the vault's root. No node is asked.
//!
//! This module is the table's format and its reader. No vault writes such a table yet: the one that will is the vault that Lean emits beside the last proof. The instruction of that vault that
//! moves its root is to write, in the same transaction, the records that the settled batches left into their cells: a key that has a cell keeps it, and a new key takes the next free one.
//!
//! Whoever follows the ledger puts the records that batches leave into [`Accounts`] ([`Accounts::write`]), which says the cell of each and whether its key is new to the tree: what the vault is
//! to be given beside the records. [`Accounts::opening`] gives the siblings that open an account under the root, in the form that the ledger's own openings have ([`crate::ledger_run`]).

use crate::ledger_run::{Dg, ZERO, bytes, chain_from, compress};
use crate::places::{EMPTY, LEVELS, place};

#[cfg(any(feature = "std", not(any(target_arch = "wasm32", target_os = "solana"))))]
pub mod joint;
#[cfg(any(feature = "std", not(any(target_arch = "wasm32", target_os = "solana"))))]
pub mod outbox;
#[cfg(any(feature = "std", not(any(target_arch = "wasm32", target_os = "solana"))))]
pub mod stage;
#[cfg(any(feature = "std", not(any(target_arch = "wasm32", target_os = "solana"))))]
mod reader;
#[cfg(any(feature = "std", not(any(target_arch = "wasm32", target_os = "solana"))))]
pub use reader::{Accounts, Kept};

/// An account's record: its six blocks, the first its key (Lean `enc`).
pub type Record = [Dg; 6];
/// Bytes of one, and of a cell.
pub const RECORD: usize = 192;

pub fn record(b: &[u8; RECORD]) -> Record {
    core::array::from_fn(|i| core::array::from_fn(|j| u64::from_le_bytes(b[32 * i + 8 * j..][..8].try_into().expect("8 bytes"))))
}

pub fn record_bytes(r: &Record) -> [u8; RECORD] {
    let mut b = [0; RECORD];
    b.chunks_exact_mut(32).zip(r).for_each(|(c, d)| c.copy_from_slice(&bytes(d)));
    b
}

/// The leaf of the accounts' tree that a record is.
pub fn leaf(r: &Record) -> Dg {
    chain_from(ZERO, r)
}

/// The root of a tree of accounts in which there are none.
pub fn no_accounts() -> Dg {
    compress(&EMPTY[LEVELS - 1], &EMPTY[LEVELS - 1])
}

/// The blocks that the ledger's root is of beside the accounts' tree (Lean `accBlocks`, `topBlocks`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct Blocks {
    /// The roots of the transactions done and of the registry.
    pub done: Dg,
    pub registry: Dg,
    /// `[fees, inbox, 0, 0]` and `[vault, slot, bond, 0]`.
    pub counts: Dg,
    pub sums: Dg,
}
pub const BLOCKS: usize = 128;

impl Blocks {
    pub fn read(b: &[u8; BLOCKS]) -> Self {
        let at = |i: usize| core::array::from_fn(|j| u64::from_le_bytes(b[32 * i + 8 * j..][..8].try_into().expect("8 bytes")));
        Blocks { done: at(0), registry: at(1), counts: at(2), sums: at(3) }
    }

    pub fn to_bytes(&self) -> [u8; BLOCKS] {
        let mut b = [0; BLOCKS];
        b.chunks_exact_mut(32).zip([&self.done, &self.registry, &self.counts, &self.sums]).for_each(|(c, d)| c.copy_from_slice(&bytes(d)));
        b
    }

    /// The root of the ledger whose accounts' tree has the root `acc`.
    pub fn root(&self, acc: &Dg) -> Dg {
        chain_from(ZERO, &[chain_from(ZERO, &[*acc, self.done, self.counts]), self.registry, self.sums])
    }
}

// --- The table ---

/// The table's accounts are at the addresses that the vault's program derives from `[TABLE_SEED, vault, number]`: the vault's address, and the account's number in four bytes, little-endian
/// ([`seeds`]). Each begins with a [`Head`], and its cells follow.
pub const TABLE_SEED: &[u8; 8] = b"SSQKEPT1";
/// Bytes of a [`Head`].
pub const HEAD: usize = 32 + BLOCKS;
/// The cells of an account of 10 MiB, which is as long as one gets, and so of every account of a table.
pub const CELLS: u32 = ((10 * 1024 * 1024 - HEAD) / RECORD) as u32;

/// The seeds of the table's account `number` of the vault at `vault`, the number as it is in them.
pub fn seeds<'a>(vault: &'a [u8; 32], number: &'a [u8; 4]) -> [&'a [u8]; 3] {
    [TABLE_SEED, vault, number]
}

/// Which account of the table has cell `i`, and where in it.
pub const fn cell_at(i: u32) -> (u32, usize) {
    (i / CELLS, HEAD + RECORD * (i % CELLS) as usize)
}

/// The length of an account of the table with room for `cells`.
pub const fn table_len(cells: u32) -> usize {
    HEAD + RECORD * cells as usize
}

/// The front of an account of the table. After the magic and the number it is zero in every account but the first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct Head {
    pub magic: u64,
    pub number: u64,
    /// Cells that have a record: the first so many of the table.
    pub used: u64,
    /// 1 once the table has the ledger of the vault's root, and from then on. Before that all but the magic and the cells is zero.
    pub loaded: u64,
    /// The blocks beside the accounts' tree, as of the vault's root. The root of the accounts' tree is not kept: a vault has no tree to compute it from, and a reader makes it from the cells.
    pub blocks: Blocks,
}
const _: () = assert!(size_of::<Head>() == HEAD);

impl Head {
    pub fn new(number: u32) -> Self {
        Head { magic: u64::from_le_bytes(*TABLE_SEED), number: number.into(), ..Head::default() }
    }

    /// Of an account's bytes.
    pub fn read(b: &[u8]) -> Option<Self> {
        let b = b.first_chunk::<HEAD>()?;
        let w = |i: usize| u64::from_le_bytes(b[8 * i..][..8].try_into().expect("8 bytes"));
        (b[..8] == *TABLE_SEED).then(|| Head {
            magic: w(0),
            number: w(1),
            used: w(2),
            loaded: w(3),
            blocks: Blocks::read(b.last_chunk().expect("the blocks")),
        })
    }

    pub fn write(&self, b: &mut [u8]) {
        for (c, w) in b.chunks_exact_mut(8).zip([self.magic, self.number, self.used, self.loaded]) {
            c.copy_from_slice(&w.to_le_bytes());
        }
        b[32..HEAD].copy_from_slice(&self.blocks.to_bytes());
    }
}

/// The place of a record's key, which is where its leaf's chain begins, and the leaf.
fn placed(r: &Record) -> [Dg; 2] {
    let at = place(&r[0]);
    [at, chain_from(at, &r[1..])]
}

#[cfg(test)]
mod tests;

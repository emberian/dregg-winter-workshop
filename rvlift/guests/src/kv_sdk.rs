// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed-footprint, allocator-free guest storage. The guest checks neither its rows nor
//! who calls: that is for a KV book, which authenticates both sides of every row against
//! one rolling root, each occupied slot under its full caller key, and caller and intent
//! against the transaction. `--rvcfg-leg` and `--rvcfg-port-leg` check none of it and
//! refuse these guests. Paths stay outside the CPU trace. A zero value denotes absence.

use core::marker::PhantomData;

pub type Word256 = [u64; 4];
pub const ROW: usize = 5;
pub const CONTEXT: usize = 22;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Layout,
    Unopened,
    Value,
    Refused,
}

/// Wire order is the 14 place words, the caller, and the four signed intent words.
/// Deltas are signed from the contract's perspective.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractCtx {
    pub tx: Word256,
    pub nonce: u64,
    pub slot: u64,
    pub account: Word256,
    pub instance: Word256,
    pub caller: Word256,
    pub asset: u64,
    pub lamports: i64,
    pub amount: i64,
    pub argument: u64,
}

impl ContractCtx {
    pub fn decode(w: &[u64; CONTEXT]) -> Self {
        let read = |i: usize| [w[i], w[i + 1], w[i + 2], w[i + 3]];
        Self {
            tx: read(0), nonce: w[4], slot: w[5], account: read(6), instance: read(10),
            caller: read(14), asset: w[18], lamports: w[19] as i64, amount: w[20] as i64,
            argument: w[21],
        }
    }

    pub fn gains(&self) -> [u64; 2] {
        [self.lamports as u64, self.amount as u64]
    }
}

/// Each row is [slot, value0, value1, value2, value3]. The same slot may be
/// read and written repeatedly in memory, and has just one opening.
pub struct KvStore<'a> {
    rows: &'a mut [[u64; ROW]],
}

impl<'a> KvStore<'a> {
    pub fn open(rows: &'a mut [[u64; ROW]]) -> Result<Self, Error> {
        if rows.is_empty() || rows.last().unwrap()[0] > u32::MAX as u64
            || rows.windows(2).any(|p| p[0][0] >= p[1][0]) {
            return Err(Error::Layout);
        }
        Ok(Self { rows })
    }

    fn index(&self, slot: u32) -> Result<usize, Error> {
        self.rows.binary_search_by_key(&u64::from(slot), |row| row[0]).map_err(|_| Error::Unopened)
    }

    pub fn read(&self, slot: u32) -> Result<Word256, Error> {
        let [_, a, b, c, d] = self.rows[self.index(slot)?];
        Ok([a, b, c, d])
    }

    pub fn write(&mut self, slot: u32, value: Word256) -> Result<(), Error> {
        let i = self.index(slot)?;
        self.rows[i][1..].copy_from_slice(&value);
        Ok(())
    }
}

/// Implementations must give each key a distinct slot, including across maps.
/// No implicit key truncation or short hash is applied.
pub trait Key {
    fn slot(self) -> u32;
}

impl Key for u32 {
    fn slot(self) -> u32 { self }
}

pub trait Value: Sized {
    fn decode(words: Word256) -> Result<Self, Error>;
    fn encode(self) -> Word256;
}

impl Value for Word256 {
    fn decode(words: Word256) -> Result<Self, Error> { Ok(words) }
    fn encode(self) -> Word256 { self }
}

impl Value for u64 {
    fn decode([n, b, c, d]: Word256) -> Result<Self, Error> {
        if b | c | d == 0 { Ok(n) } else { Err(Error::Value) }
    }
    fn encode(self) -> Word256 { [self, 0, 0, 0] }
}

/// A typed view of storage. Use disjoint slot ranges for independently typed maps.
pub struct Map<K, V>(PhantomData<(K, V)>);

impl<K: Key, V: Value> Map<K, V> {
    pub const fn new() -> Self { Self(PhantomData) }

    pub fn get(&self, store: &KvStore<'_>, key: K) -> Result<Option<V>, Error> {
        match store.read(key.slot())? {
            [0, 0, 0, 0] => Ok(None),
            v => V::decode(v).map(Some),
        }
    }

    pub fn insert(&self, store: &mut KvStore<'_>, key: K, value: V) -> Result<(), Error> {
        let v = value.encode();
        if v == [0; 4] { return Err(Error::Value); }
        store.write(key.slot(), v)
    }

    pub fn remove(&self, store: &mut KvStore<'_>, key: K) -> Result<(), Error> {
        store.write(key.slot(), [0; 4])
    }
}

impl<K: Key, V: Value> Default for Map<K, V> {
    fn default() -> Self { Self::new() }
}

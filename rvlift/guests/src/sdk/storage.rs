// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-boilerplate `no_std` storage abstractions (`StorageCell<T>`, `StorageMap<K, V>`,
//! `CallerCell<V>`) over the Lean-proved depth-64 full-key sparse Merkle KV book
//! (`ssq_rvcfg_portfolio_kv_leg_v1`).
//!
//! Every row is `[ns, key0, key1, key2, key3, val0, val1, val2, val3, present]` (10 u64 words):
//! - `present = 0` means absent (value words MUST be zero);
//! - `present = 1` means present (even if `val == [0; 4]`, cryptographically distinct from absence).
//! - The registered Lean SemVM verifier book derives `derivedKey = H(["SSQPKVK1", ns, 0, 0], key)`
//!   and checks both old and new depth-64 sparse Merkle openings against `pre_root -> post_root`
//!   natively, keeping software Keccak completely out of the RV64IMC CPU trace!

use core::marker::PhantomData;

use super::hash::{Word256, ZERO};

pub type Address = Word256;

/// Exact row width in 64-bit words matching Lean `PortfolioKvLeg.rowWords`.
pub const ROW_WORDS: usize = 10;

/// Maximum rows per registered call matching Lean `PortfolioKvLeg.maxSlots`.
pub const MAX_SLOTS_LIMIT: usize = 8;

/// Contract execution / SDK error codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContractError {
    Layout,
    Unopened,
    Value,
    Unauthorized,
    InvalidOp,
    InvalidDelta,
    InsufficientLiquidity,
    Undercollateralized,
    NotUnderwater,
    SeizureExceedsCap,
    SlippageExceeded,
    Overflow,
    Refused,
}

/// Encode a typed storage key into its canonical 256-bit `raw_key` representation.
pub trait KeyCodec: Copy {
    fn encode_key(self) -> Word256;
}

impl KeyCodec for Word256 {
    #[inline(always)]
    fn encode_key(self) -> Word256 {
        self
    }
}

impl KeyCodec for u64 {
    #[inline(always)]
    fn encode_key(self) -> Word256 {
        [self, 0, 0, 0]
    }
}

impl KeyCodec for u32 {
    #[inline(always)]
    fn encode_key(self) -> Word256 {
        [u64::from(self), 0, 0, 0]
    }
}

impl KeyCodec for (u64, u64) {
    #[inline(always)]
    fn encode_key(self) -> Word256 {
        [self.0, self.1, 0, 0]
    }
}

/// Encode/decode a typed storage value to/from 4 little-endian 64-bit words.
/// Unlike v1 `kv_sdk`, `[0, 0, 0, 0]` IS a completely valid present value because
/// presence is tracked explicitly in word 9 (`present ∈ {0, 1}`).
pub trait ValueCodec: Sized {
    fn decode_val(words: Word256) -> Result<Self, ContractError>;
    fn encode_val(self) -> Word256;
}

impl ValueCodec for Word256 {
    #[inline(always)]
    fn decode_val(words: Word256) -> Result<Self, ContractError> {
        Ok(words)
    }
    #[inline(always)]
    fn encode_val(self) -> Word256 {
        self
    }
}

impl ValueCodec for u64 {
    #[inline(always)]
    fn decode_val([n, b, c, d]: Word256) -> Result<Self, ContractError> {
        if (b | c | d) == 0 {
            Ok(n)
        } else {
            Err(ContractError::Value)
        }
    }
    #[inline(always)]
    fn encode_val(self) -> Word256 {
        [self, 0, 0, 0]
    }
}

impl ValueCodec for (u64, u64) {
    #[inline(always)]
    fn decode_val([a, b, c, d]: Word256) -> Result<Self, ContractError> {
        if (c | d) == 0 {
            Ok((a, b))
        } else {
            Err(ContractError::Value)
        }
    }
    #[inline(always)]
    fn encode_val(self) -> Word256 {
        [self.0, self.1, 0, 0]
    }
}

/// Storage backend trait implemented by BOTH:
/// - `GuestKv` inside the `no_std` RV64IMC guest (stack-allocated opened rows), AND
/// - `RecordingKv` on the host (`KvStateStore`), which transparently intercepts every read/write
///   during off-chain simulation to build sorted depth-64 Merkle openings automatically!
pub trait KvStorage {
    fn get_raw(&mut self, ns: u64, key: Word256) -> Result<Option<Word256>, ContractError>;
    fn set_raw(&mut self, ns: u64, key: Word256, value: Word256) -> Result<(), ContractError>;
    fn remove_raw(&mut self, ns: u64, key: Word256) -> Result<(), ContractError>;
    /// Find an opened row in namespace `ns` matching a 56-bit key-prefix hint (`key[0] & ((1<<56)-1)`),
    /// useful when a caller (e.g., liquidator) targets another user's position bound by `ctx.arg_u56()`.
    fn find_key_by_tag56(&self, ns: u64, tag56: u64) -> Result<Word256, ContractError>;
}

/// Convert an 8-byte ASCII namespace tag into its canonical little-endian `u64` namespace word.
#[inline(always)]
pub const fn ns_id(tag: [u8; 8]) -> u64 {
    u64::from_le_bytes(tag)
}

/// Stack-allocated, allocator-free guest KV handle over `active_rows` opened rows.
///
/// The Lean SemVM book enforces that all `active_rows` have strictly increasing derived path
/// indices (`(derivedKey ns rawKey).a`), hence all `(ns, rawKey)` pairs are pairwise distinct.
/// Reads and writes within one transaction hit the same in-memory row buffer; the book verifies
/// the initial opening against `pre_root` and the final write against `post_root`.
pub struct GuestKv<'a, const MAX_SLOTS: usize> {
    rows: &'a mut [[u64; ROW_WORDS]; MAX_SLOTS],
    active: usize,
}

impl<'a, const MAX_SLOTS: usize> GuestKv<'a, MAX_SLOTS> {
    pub fn open(
        rows: &'a mut [[u64; ROW_WORDS]; MAX_SLOTS],
        active: usize,
    ) -> Result<Self, ContractError> {
        if MAX_SLOTS == 0 || MAX_SLOTS > MAX_SLOTS_LIMIT || active == 0 || active > MAX_SLOTS {
            return Err(ContractError::Layout);
        }
        // Check canonical presence invariants on active rows and all-zero on inactive rows.
        for i in 0..active {
            let p = rows[i][9];
            if p > 1 {
                return Err(ContractError::Layout);
            }
            if p == 0 && (rows[i][5] | rows[i][6] | rows[i][7] | rows[i][8]) != 0 {
                return Err(ContractError::Layout);
            }
            // Reject duplicate (ns, raw_key) in guest too (defense in depth alongside book ordering).
            for j in 0..i {
                if rows[j][0] == rows[i][0]
                    && rows[j][1] == rows[i][1]
                    && rows[j][2] == rows[i][2]
                    && rows[j][3] == rows[i][3]
                    && rows[j][4] == rows[i][4]
                {
                    return Err(ContractError::Layout);
                }
            }
        }
        for row in &rows[active..] {
            if row.iter().any(|&w| w != 0) {
                return Err(ContractError::Layout);
            }
        }
        Ok(Self { rows, active })
    }

    #[inline]
    fn locate(&self, ns: u64, key: Word256) -> Result<usize, ContractError> {
        for i in 0..self.active {
            let r = &self.rows[i];
            if r[0] == ns && r[1] == key[0] && r[2] == key[1] && r[3] == key[2] && r[4] == key[3] {
                return Ok(i);
            }
        }
        Err(ContractError::Unopened)
    }
}

impl<const MAX_SLOTS: usize> KvStorage for GuestKv<'_, MAX_SLOTS> {
    fn get_raw(&mut self, ns: u64, key: Word256) -> Result<Option<Word256>, ContractError> {
        let i = self.locate(ns, key)?;
        let r = &self.rows[i];
        if r[9] == 0 {
            Ok(None)
        } else {
            Ok(Some([r[5], r[6], r[7], r[8]]))
        }
    }

    fn set_raw(&mut self, ns: u64, key: Word256, value: Word256) -> Result<(), ContractError> {
        let i = self.locate(ns, key)?;
        self.rows[i][5..9].copy_from_slice(&value);
        self.rows[i][9] = 1;
        Ok(())
    }

    fn remove_raw(&mut self, ns: u64, key: Word256) -> Result<(), ContractError> {
        let i = self.locate(ns, key)?;
        self.rows[i][5..9].copy_from_slice(&ZERO);
        self.rows[i][9] = 0;
        Ok(())
    }

    fn find_key_by_tag56(&self, ns: u64, tag56: u64) -> Result<Word256, ContractError> {
        let mask = (1u64 << 56) - 1;
        let want = tag56 & mask;
        let mut found: Option<Word256> = None;
        for i in 0..self.active {
            let r = &self.rows[i];
            if r[0] == ns && (r[1] & mask) == want {
                if found.is_some() {
                    return Err(ContractError::Layout);
                }
                found = Some([r[1], r[2], r[3], r[4]]);
            }
        }
        found.ok_or(ContractError::Unopened)
    }
}

/// Typed singleton contract cell (`StorageCell<T>`) addressed by a unique 8-byte namespace tag.
/// Readable and writable by contract logic across all callers (e.g., oracle price, pool reserves).
pub struct StorageCell<T> {
    ns: u64,
    _marker: PhantomData<T>,
}

impl<T: ValueCodec> StorageCell<T> {
    pub const fn new(tag: [u8; 8]) -> Self {
        Self { ns: ns_id(tag), _marker: PhantomData }
    }

    pub const fn namespace(&self) -> u64 {
        self.ns
    }

    pub fn get<S: KvStorage>(&self, db: &mut S) -> Result<Option<T>, ContractError> {
        match db.get_raw(self.ns, ZERO)? {
            None => Ok(None),
            Some(w) => T::decode_val(w).map(Some),
        }
    }

    pub fn set<S: KvStorage>(&self, db: &mut S, value: T) -> Result<(), ContractError> {
        db.set_raw(self.ns, ZERO, value.encode_val())
    }

    pub fn clear<S: KvStorage>(&self, db: &mut S) -> Result<(), ContractError> {
        db.remove_raw(self.ns, ZERO)
    }
}

/// Typed sparse key-value map (`StorageMap<K, V>`) backed by the contract's depth-64 sparse Merkle
/// tree (`2^64` addressable slots, full `(ns, key)` cryptographic domain separation, explicit
/// presence bit so `Some(0)` is distinct from `None`).
pub struct StorageMap<K, V> {
    ns: u64,
    _marker: PhantomData<(K, V)>,
}

impl<K: KeyCodec, V: ValueCodec> StorageMap<K, V> {
    pub const fn new(tag: [u8; 8]) -> Self {
        Self { ns: ns_id(tag), _marker: PhantomData }
    }

    pub const fn namespace(&self) -> u64 {
        self.ns
    }

    pub fn get<S: KvStorage>(&self, db: &mut S, key: K) -> Result<Option<V>, ContractError> {
        match db.get_raw(self.ns, key.encode_key())? {
            None => Ok(None),
            Some(w) => V::decode_val(w).map(Some),
        }
    }

    pub fn insert<S: KvStorage>(&self, db: &mut S, key: K, value: V) -> Result<(), ContractError> {
        db.set_raw(self.ns, key.encode_key(), value.encode_val())
    }

    pub fn remove<S: KvStorage>(&self, db: &mut S, key: K) -> Result<(), ContractError> {
        db.remove_raw(self.ns, key.encode_key())
    }
}

/// Typed per-caller cell (`CallerCell<V>`), keying directly by the authenticated 256-bit `ctx.caller`.
pub struct CallerCell<V> {
    ns: u64,
    _marker: PhantomData<V>,
}

impl<V: ValueCodec> CallerCell<V> {
    pub const fn new(tag: [u8; 8]) -> Self {
        Self { ns: ns_id(tag), _marker: PhantomData }
    }

    pub const fn namespace(&self) -> u64 {
        self.ns
    }

    pub fn get<S: KvStorage>(&self, db: &mut S, caller: Address) -> Result<Option<V>, ContractError> {
        match db.get_raw(self.ns, caller)? {
            None => Ok(None),
            Some(w) => V::decode_val(w).map(Some),
        }
    }

    pub fn set<S: KvStorage>(&self, db: &mut S, caller: Address, value: V) -> Result<(), ContractError> {
        db.set_raw(self.ns, caller, value.encode_val())
    }

    pub fn remove<S: KvStorage>(&self, db: &mut S, caller: Address) -> Result<(), ContractError> {
        db.remove_raw(self.ns, caller)
    }
}

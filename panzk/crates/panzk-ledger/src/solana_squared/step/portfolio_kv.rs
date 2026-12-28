// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host witness-builder (`KvStateStore`, `RecordingKv`), dual-mode transaction planners
//! (`PortfolioBundle` Mode 0 and `PortfolioRightsPlan` Mode 1), and prover/wrapper bindings
//! (`PortfolioProgram`, `RvCfgWrapper`) for `ssq_rvcfg_portfolio_kv_leg_v1`.
//!
//! Developers write pure `no_std` Rust methods using `sdk::{StorageCell, StorageMap, Context}`.
//! Off-chain simulation through `KvStateStore` intercepts every read/write automatically, derives
//! sorted depth-64 sparse Merkle openings, and prepares canonical witnesses for `rv-cfg-wit`,
//! `PortfolioProgram`, `RvCfgWrapper`, and `ClosingBook` lanes 18 + 19.

#[path = "../../../../../../rvlift/guests/src/sdk/mod.rs"]
pub mod sdk;

#[path = "portfolio_kv/bound_set.rs"]
mod bound_set;
pub use bound_set::{BoundProgram, BoundSet, BoundSetRegistration};

#[path = "portfolio_kv/proof.rs"]
mod proof;
pub use proof::{
    PortfolioGuest, PortfolioProgram, PortfolioRegistration, PortfolioWitness, RvCfgWrapper,
    WrappedRegistration,
};

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use crate::solana_squared::step::{
    Auth, Batch, LIMIT, Moves, OwingPort, Root, Signature, StepError, StepLeg, StepRightsBook,
    Transaction, ZERO, chain,
    closing::{Place, ProvenLeg, RightsLegs},
    h, narrow,
    rights_proof::{self, RightsTx, Signed},
    sig_ok,
    span::recursive::mosaic::commitment,
    tx_of, wide,
};
use sdk::{
    Address, Context, ContractError, DELTA_WORDS, GuestKv, HEADER_SUFFIX_WORDS, KV_DEPTH,
    KvStorage, MAX_DELTAS_LIMIT, MAX_SLOTS_LIMIT, PLACE_WORDS, PORTFOLIO_BUNDLE_TAG, PortfolioDelta,
    ROW_WORDS, TxMode, Word256,
    hash::{derived_key, kv_leaf},
};

type Result<T> = std::result::Result<T, StepError>;

const MAX_BUNDLE_PAIRS: usize = 3;
const MAX_RIGHTS_OWNERS: usize = rights_proof::OWNERS;
const MAX_RIGHTS_CELLS: usize = rights_proof::CELLS;

/// Empty-subtree hashes for depth `0..=64`: `empty64(0) = ZERO`, `empty64(l+1) = h(e, e)`.
pub fn empty64(level: usize) -> Root {
    static EMPTY: OnceLock<Vec<Root>> = OnceLock::new();
    EMPTY.get_or_init(|| {
        std::iter::successors(Some(ZERO), |x| Some(h(*x, *x)))
            .take(KV_DEPTH + 1)
            .collect()
    })[level]
}

/// Climb a single leaf hash `leaf` at `index` through `height` empty siblings.
fn climb_empty(mut hash: Root, index: u64, height: usize) -> Root {
    for l in 0..height {
        let e = empty64(l);
        hash = if ((index >> l) & 1) == 1 { h(e, hash) } else { h(hash, e) };
    }
    hash
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry64 {
    ns: u64,
    raw_key: Word256,
    value: Word256,
}

type Link64 = Option<Arc<Node64>>;

#[derive(Debug)]
enum Node64 {
    /// Path-compressed singleton subtree at `level`: holds the sole present leaf in this subtree.
    Singleton {
        index: u64,
        hash: Root,
        leaf_hash: Root,
        entry: Entry64,
    },
    /// Internal split node with children at `level - 1`.
    Branch {
        hash: Root,
        left: Link64,
        right: Link64,
    },
}

impl Node64 {
    fn hash(&self) -> Root {
        match self {
            Node64::Singleton { hash, .. } | Node64::Branch { hash, .. } => *hash,
        }
    }

    fn singleton(level: usize, index: u64, leaf_hash: Root, entry: Entry64) -> Arc<Self> {
        Arc::new(Node64::Singleton {
            index,
            hash: climb_empty(leaf_hash, index, level),
            leaf_hash,
            entry,
        })
    }

    fn branch(level: usize, left: Link64, right: Link64) -> Link64 {
        match (left, right) {
            (None, None) => None,
            (Some(l), None) => match l.as_ref() {
                Node64::Singleton { index, leaf_hash, entry, .. } => {
                    Some(Self::singleton(level, *index, *leaf_hash, entry.clone()))
                }
                Node64::Branch { hash, .. } => Some(Arc::new(Node64::Branch {
                    hash: h(*hash, empty64(level - 1)),
                    left: Some(l),
                    right: None,
                })),
            },
            (None, Some(r)) => match r.as_ref() {
                Node64::Singleton { index, leaf_hash, entry, .. } => {
                    Some(Self::singleton(level, *index, *leaf_hash, entry.clone()))
                }
                Node64::Branch { hash, .. } => Some(Arc::new(Node64::Branch {
                    hash: h(empty64(level - 1), *hash),
                    left: None,
                    right: Some(r),
                })),
            },
            (Some(l), Some(r)) => Some(Arc::new(Node64::Branch {
                hash: h(l.hash(), r.hash()),
                left: Some(l),
                right: Some(r),
            })),
        }
    }
}

fn node_get(node: &Link64, level: usize, index: u64) -> Option<&Entry64> {
    let n = node.as_deref()?;
    match n {
        Node64::Singleton { index: i, entry, .. } => (*i == index).then_some(entry),
        Node64::Branch { left, right, .. } => {
            let child = if ((index >> (level - 1)) & 1) == 1 { right } else { left };
            node_get(child, level - 1, index)
        }
    }
}

fn node_siblings(node: &Link64, level: usize, index: u64, out: &mut [Root; KV_DEPTH]) {
    if level == 0 {
        return;
    }
    let Some(n) = node.as_deref() else {
        for l in 0..level {
            out[l] = empty64(l);
        }
        return;
    };
    match n {
        Node64::Singleton { index: other, leaf_hash, .. } => {
            for l in 0..level {
                out[l] = empty64(l);
            }
            let diff = other ^ index;
            if diff != 0 {
                let split = 63 - diff.leading_zeros() as usize;
                debug_assert!(split < level);
                out[split] = climb_empty(*leaf_hash, *other, split);
            }
        }
        Node64::Branch { left, right, .. } => {
            let bit = ((index >> (level - 1)) & 1) == 1;
            let (same, sib) = if bit { (right, left) } else { (left, right) };
            out[level - 1] = sib.as_deref().map_or_else(|| empty64(level - 1), Node64::hash);
            node_siblings(same, level - 1, index, out);
        }
    }
}

fn node_put(
    node: &Link64,
    level: usize,
    index: u64,
    leaf_hash: Root,
    entry: Entry64,
) -> Result<Link64> {
    if level == 0 {
        if let Some(Node64::Singleton { entry: existing, .. }) = node.as_deref() {
            if (existing.ns, existing.raw_key) != (entry.ns, entry.raw_key) {
                return Err(StepError::Place);
            }
        }
        return Ok(Some(Node64::singleton(0, index, leaf_hash, entry)));
    }
    match node.as_deref() {
        None => Ok(Some(Node64::singleton(level, index, leaf_hash, entry))),
        Some(Node64::Singleton {
            index: existing_idx,
            leaf_hash: existing_lh,
            entry: existing_entry,
            ..
        }) => {
            if *existing_idx == index {
                if (existing_entry.ns, existing_entry.raw_key) != (entry.ns, entry.raw_key) {
                    return Err(StepError::Place);
                }
                return Ok(Some(Node64::singleton(level, index, leaf_hash, entry)));
            }
            // Split the two distinct path indices down until their bits diverge.
            let bit_new = ((index >> (level - 1)) & 1) == 1;
            let bit_old = ((*existing_idx >> (level - 1)) & 1) == 1;
            if bit_new != bit_old {
                let s_new = Node64::singleton(level - 1, index, leaf_hash, entry);
                let s_old =
                    Node64::singleton(level - 1, *existing_idx, *existing_lh, existing_entry.clone());
                let (left, right) = if bit_new { (Some(s_old), Some(s_new)) } else { (Some(s_new), Some(s_old)) };
                Ok(Node64::branch(level, left, right))
            } else {
                let pushed =
                    Some(Node64::singleton(level - 1, *existing_idx, *existing_lh, existing_entry.clone()));
                let sub = node_put(&pushed, level - 1, index, leaf_hash, entry)?;
                let (left, right) = if bit_new { (None, sub) } else { (sub, None) };
                Ok(Node64::branch(level, left, right))
            }
        }
        Some(Node64::Branch { left, right, .. }) => {
            let bit = ((index >> (level - 1)) & 1) == 1;
            if bit {
                let new_r = node_put(right, level - 1, index, leaf_hash, entry)?;
                Ok(Node64::branch(level, left.clone(), new_r))
            } else {
                let new_l = node_put(left, level - 1, index, leaf_hash, entry)?;
                Ok(Node64::branch(level, new_l, right.clone()))
            }
        }
    }
}

fn node_remove(node: &Link64, level: usize, index: u64, ns: u64, raw_key: Word256) -> Result<Link64> {
    let Some(n) = node.as_deref() else {
        return Ok(None);
    };
    match n {
        Node64::Singleton { index: i, entry, .. } => {
            if *i != index {
                return Ok(node.clone());
            }
            if (entry.ns, entry.raw_key) != (ns, raw_key) {
                return Err(StepError::Place);
            }
            Ok(None)
        }
        Node64::Branch { left, right, .. } => {
            let bit = ((index >> (level - 1)) & 1) == 1;
            if bit {
                let new_r = node_remove(right, level - 1, index, ns, raw_key)?;
                Ok(Node64::branch(level, left.clone(), new_r))
            } else {
                let new_l = node_remove(left, level - 1, index, ns, raw_key)?;
                Ok(Node64::branch(level, new_l, right.clone()))
            }
        }
    }
}

/// Persistent copy-on-write **depth-64 sparse Merkle KV store** with path compression.
///
/// Scales effortlessly to `10^5+` (`100,000+`) populated entries with `O(1)` snapshot cloning,
/// canonical history-independent roots, explicit presence (`Some([0; 4])` distinct from `None`),
/// and full `(ns, raw_key)` cryptographic collision protection.
#[derive(Clone, Default)]
pub struct KvStateStore {
    root: Link64,
    /// Secondary `(ns, key[0] & ((1<<56)-1)) -> key` index for O(log N) tag56 lookup (e.g., liquidation).
    tag56: BTreeMap<(u64, u64), Word256>,
    len: usize,
}

impl KvStateStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn root(&self) -> Root {
        self.root.as_deref().map_or_else(|| empty64(KV_DEPTH), Node64::hash)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Read `(ns, raw_key)`. Returns `Ok(None)` if absent, `Ok(Some(val))` if present,
    /// or `Err(StepError::Place)` if another `(ns', raw_key')` occupies the exact same 64-bit path.
    pub fn get_raw(&self, ns: u64, raw_key: Word256) -> Result<Option<Word256>> {
        let idx = derived_key(ns, raw_key)[0];
        match node_get(&self.root, KV_DEPTH, idx) {
            None => Ok(None),
            Some(e) if (e.ns, e.raw_key) == (ns, raw_key) => Ok(Some(e.value)),
            Some(_) => Err(StepError::Place),
        }
    }

    /// Read a typed `StorageCell<T>` value directly off-chain.
    pub fn get_cell<T: sdk::ValueCodec>(&self, cell: &sdk::StorageCell<T>) -> Result<Option<T>> {
        match self.get_raw(cell.namespace(), ZERO)? {
            None => Ok(None),
            Some(w) => T::decode_val(w).map(Some).map_err(|_| StepError::Refused),
        }
    }

    /// Read a typed `StorageMap<K, V>` entry directly off-chain.
    pub fn get_map<K: sdk::KeyCodec, V: sdk::ValueCodec>(
        &self,
        map: &sdk::StorageMap<K, V>,
        key: K,
    ) -> Result<Option<V>> {
        match self.get_raw(map.namespace(), key.encode_key())? {
            None => Ok(None),
            Some(w) => V::decode_val(w).map(Some).map_err(|_| StepError::Refused),
        }
    }

    /// Extract the 64 sibling digests along the path of `(ns, raw_key)` in the current snapshot.
    pub fn siblings(&self, ns: u64, raw_key: Word256) -> [Root; KV_DEPTH] {
        let idx = derived_key(ns, raw_key)[0];
        let mut out = [ZERO; KV_DEPTH];
        node_siblings(&self.root, KV_DEPTH, idx, &mut out);
        out
    }

    /// Insert or update `(ns, raw_key) -> value` (with `present = true`, even if `value == ZERO`),
    /// returning the 64 siblings used by the opening.
    pub fn put_raw(&mut self, ns: u64, raw_key: Word256, value: Word256) -> Result<[Root; KV_DEPTH]> {
        let was_present = self.get_raw(ns, raw_key)?.is_some();
        let dk = derived_key(ns, raw_key);
        let idx = dk[0];
        let sibs = self.siblings(ns, raw_key);
        let lh = kv_leaf(ns, raw_key, value, true);
        let entry = Entry64 { ns, raw_key, value };
        self.root = node_put(&self.root, KV_DEPTH, idx, lh, entry)?;
        if !was_present {
            self.len += 1;
            self.tag56.insert((ns, raw_key[0] & ((1u64 << 56) - 1)), raw_key);
        }
        Ok(sibs)
    }

    /// Insert a typed `StorageCell<T>` value off-chain (useful for seeding fixtures/genesis).
    pub fn put_cell<T: sdk::ValueCodec>(
        &mut self,
        cell: &sdk::StorageCell<T>,
        value: T,
    ) -> Result<[Root; KV_DEPTH]> {
        self.put_raw(cell.namespace(), ZERO, value.encode_val())
    }

    /// Insert a typed `StorageMap<K, V>` entry off-chain (e.g., populating `10^5` sparse positions!).
    pub fn put_map<K: sdk::KeyCodec, V: sdk::ValueCodec>(
        &mut self,
        map: &sdk::StorageMap<K, V>,
        key: K,
        value: V,
    ) -> Result<[Root; KV_DEPTH]> {
        self.put_raw(map.namespace(), key.encode_key(), value.encode_val())
    }

    /// Remove `(ns, raw_key)` (transitioning `present` to `false` and leaf hash to `ZERO`),
    /// returning the 64 siblings used by the opening.
    pub fn remove_raw(&mut self, ns: u64, raw_key: Word256) -> Result<[Root; KV_DEPTH]> {
        let was_present = self.get_raw(ns, raw_key)?.is_some();
        let idx = derived_key(ns, raw_key)[0];
        let sibs = self.siblings(ns, raw_key);
        self.root = node_remove(&self.root, KV_DEPTH, idx, ns, raw_key)?;
        if was_present {
            self.len -= 1;
            self.tag56.remove(&(ns, raw_key[0] & ((1u64 << 56) - 1)));
        }
        Ok(sibs)
    }

    /// Apply a batch of `(ns, raw_key, Option<value>)` updates, returning `(next_root, siblings)` per row.
    fn apply_sorted_rows(
        &self,
        rows: &[(u64, Word256, Option<Word256>)],
    ) -> Result<(Self, Vec<Root>)> {
        let mut after = self.clone();
        let mut paths = Vec::with_capacity((KV_DEPTH + 1) * rows.len());
        for &(ns, key, new_val) in rows {
            let sibs = match new_val {
                Some(v) => after.put_raw(ns, key, v)?,
                None => after.remove_raw(ns, key)?,
            };
            paths.push(after.root());
            paths.extend(sibs);
        }
        Ok((after, paths))
    }

    fn find_by_tag56(&self, ns: u64, tag56: u64) -> Option<Word256> {
        self.tag56.get(&(ns, tag56 & ((1u64 << 56) - 1))).copied()
    }
}

/// Transparent recording backend for off-chain simulation: runs the exact `no_std` guest method
/// against a live `KvStateStore` and records every accessed `(ns, raw_key)` automatically!
pub struct RecordingKv<'a> {
    store: &'a KvStateStore,
    /// Map from `(ns, raw_key)` to `(initial_val, current_val)`.
    touched: BTreeMap<(u64, Word256), (Option<Word256>, Option<Word256>)>,
}

impl<'a> RecordingKv<'a> {
    pub fn new(store: &'a KvStateStore) -> Self {
        Self { store, touched: BTreeMap::new() }
    }

    fn load(&mut self, ns: u64, key: Word256) -> std::result::Result<Option<Word256>, ContractError> {
        if let Some(&(_, cur)) = self.touched.get(&(ns, key)) {
            return Ok(cur);
        }
        let init = self.store.get_raw(ns, key).map_err(|_| ContractError::Layout)?;
        self.touched.insert((ns, key), (init, init));
        Ok(init)
    }
}

impl KvStorage for RecordingKv<'_> {
    fn get_raw(&mut self, ns: u64, key: Word256) -> std::result::Result<Option<Word256>, ContractError> {
        self.load(ns, key)
    }

    fn set_raw(
        &mut self,
        ns: u64,
        key: Word256,
        value: Word256,
    ) -> std::result::Result<(), ContractError> {
        self.load(ns, key)?;
        self.touched.get_mut(&(ns, key)).unwrap().1 = Some(value);
        Ok(())
    }

    fn remove_raw(&mut self, ns: u64, key: Word256) -> std::result::Result<(), ContractError> {
        self.load(ns, key)?;
        self.touched.get_mut(&(ns, key)).unwrap().1 = None;
        Ok(())
    }

    fn find_key_by_tag56(&self, ns: u64, tag56: u64) -> std::result::Result<Word256, ContractError> {
        let mask = (1u64 << 56) - 1;
        let want = tag56 & mask;
        for &(k_ns, k_raw) in self.touched.keys() {
            if k_ns == ns && (k_raw[0] & mask) == want {
                return Ok(k_raw);
            }
        }
        self.store.find_by_tag56(ns, want).ok_or(ContractError::Unopened)
    }
}

/// Private witness payload prepared by off-chain simulation, ready for `PortfolioGuest::record`.
#[derive(Clone)]
pub struct PreparedCall {
    pub(crate) before: Root,
    pub(crate) after: KvStateStore,
    pub(crate) input: Vec<u64>,
    pub(crate) output: Vec<u64>,
    pub(crate) paths: Vec<Root>,
    pub(crate) manifest: Vec<u64>,
    /// For Mode 1 (`RightsTx`): 32 cell-key digests placed at `cells_ptr` in the SemVM arena.
    pub(crate) rights_cells: Option<Vec<Root>>,
    pub(crate) asset: u64,
    pub(crate) max_slots: usize,
    pub(crate) max_deltas: usize,
    pub(crate) active_rows: usize,
    pub(crate) mode: TxMode,
}

impl PreparedCall {
    pub fn before_root(&self) -> Root {
        self.before
    }
    /// Override `before` root (for negative-control testing of forged pre-state witnesses).
    pub fn set_before_root(&mut self, root: Root) {
        self.before = root;
    }
    pub fn after(&self) -> &KvStateStore {
        &self.after
    }
    pub fn input_bytes(&self) -> Vec<u8> {
        self.input.iter().flat_map(|w| w.to_le_bytes()).collect()
    }
    pub fn output_bytes(&self) -> Vec<u8> {
        self.output.iter().flat_map(|w| w.to_le_bytes()).collect()
    }
    pub fn paths(&self) -> &[Root] {
        &self.paths
    }
    pub fn active_rows(&self) -> usize {
        self.active_rows
    }
    pub fn mode(&self) -> TxMode {
        self.mode
    }
}

/// Pack a `Context` + sorted active rows into canonical `(input_words, output_words, paths, after)`
/// and verify that re-running `apply` under `GuestKv` reproduces `output_words` identically.
#[allow(clippy::too_many_arguments)]
fn finalize_prepared<const MAX_SLOTS: usize, const MAX_DELTAS: usize>(
    store: &KvStateStore,
    place: Place,
    caller: Address,
    asset: u64,
    lamports: i64,
    amount: i64,
    call_arg: u64,
    mode: TxMode,
    deltas: &[PortfolioDelta],
    manifest: Vec<u64>,
    rights_cells: Option<Vec<Root>>,
    apply_rec: impl FnOnce(&Context<MAX_DELTAS>, &mut RecordingKv<'_>) -> std::result::Result<(), ContractError>,
    apply_guest: impl FnOnce(&Context<MAX_DELTAS>, &mut GuestKv<'_, MAX_SLOTS>) -> std::result::Result<(), ContractError>,
) -> Result<PreparedCall> {
    if MAX_SLOTS == 0 || MAX_SLOTS > MAX_SLOTS_LIMIT || MAX_DELTAS == 0 || MAX_DELTAS > MAX_DELTAS_LIMIT {
        return Err(StepError::Shape("invalid portfolio KV capacity"));
    }
    if deltas.len() > MAX_DELTAS
        || (mode == TxMode::Bundle && !deltas.is_empty())
        || (mode == TxMode::Portfolio && deltas.is_empty())
    {
        return Err(StepError::Shape("invalid portfolio delta count"));
    }
    let mut deltas_buf = [PortfolioDelta::EMPTY; MAX_DELTAS];
    for (dst, &src) in deltas_buf.iter_mut().zip(deltas) {
        if src.delta == 0 || src.delta.unsigned_abs() >= LIMIT {
            return Err(StepError::Shape("invalid portfolio delta amount"));
        }
        *dst = src;
    }

    // Pass 1: run developer's normal Rust contract method against RecordingKv to discover all touched keys.
    let probe_ctx = Context::<MAX_DELTAS> {
        tx: place.tx,
        nonce: place.nonce,
        slot: place.slot,
        account: place.key,
        instance: place.inst,
        caller,
        asset,
        lamports,
        amount,
        call_arg,
        mode,
        num_deltas: deltas.len(),
        active_rows: 1,
        deltas_buf,
    };
    let mut rec = RecordingKv::new(store);
    apply_rec(&probe_ctx, &mut rec).map_err(|_| StepError::Refused)?;
    if rec.touched.is_empty() || rec.touched.len() > MAX_SLOTS {
        return Err(StepError::Shape("touched KV rows outside 1..=MAX_SLOTS"));
    }

    // Sort all touched `(ns, raw_key)` rows strictly by derived 64-bit path index.
    let mut ordered: Vec<(u64, u64, Word256, Option<Word256>, Option<Word256>)> = rec
        .touched
        .into_iter()
        .map(|((ns, k), (old, new))| (derived_key(ns, k)[0], ns, k, old, new))
        .collect();
    ordered.sort_by_key(|r| r.0);
    if ordered.windows(2).any(|w| w[0].0 >= w[1].0) {
        return Err(StepError::Place);
    }
    let active_rows = ordered.len();

    // Build canonical stdin rows & context tail.
    let mut in_rows = [[0u64; ROW_WORDS]; MAX_SLOTS];
    for (i, &(_, ns, key, old_opt, _)) in ordered.iter().enumerate() {
        in_rows[i][0] = ns;
        in_rows[i][1..5].copy_from_slice(&key);
        if let Some(v) = old_opt {
            in_rows[i][5..9].copy_from_slice(&v);
            in_rows[i][9] = 1;
        }
    }
    let mut head = [0u64; PLACE_WORDS + HEADER_SUFFIX_WORDS];
    head[0..14].copy_from_slice(&place.outs());
    head[14..18].copy_from_slice(&caller);
    head[18..22].copy_from_slice(&[asset, lamports as u64, amount as u64, call_arg]);
    head[22..26].copy_from_slice(&[mode as u64, deltas.len() as u64, active_rows as u64, 0]);
    let mut raw_deltas = [[0u64; DELTA_WORDS]; MAX_DELTAS];
    for (j, d) in deltas.iter().enumerate() {
        raw_deltas[j] = d.encode_words();
    }
    let mut input = Vec::with_capacity(MAX_SLOTS * ROW_WORDS + head.len() + MAX_DELTAS * DELTA_WORDS);
    input.extend_from_slice(in_rows.as_flattened());
    input.extend_from_slice(&head);
    input.extend_from_slice(raw_deltas.as_flattened());

    // Pass 2: execute the exact GuestKv path natively to verify byte-for-byte determinism!
    let mut out_rows = in_rows;
    let guest_ctx = Context::<MAX_DELTAS>::decode_parts(&head, &raw_deltas).map_err(|_| StepError::Refused)?;
    let mut guest_db = GuestKv::<MAX_SLOTS>::open(&mut out_rows, active_rows).map_err(|_| StepError::Refused)?;
    apply_guest(&guest_ctx, &mut guest_db).map_err(|_| StepError::Refused)?;
    for (i, &(_, ns, key, _, expected_new)) in ordered.iter().enumerate() {
        let got_new = if out_rows[i][9] == 1 {
            Some([out_rows[i][5], out_rows[i][6], out_rows[i][7], out_rows[i][8]])
        } else {
            None
        };
        if out_rows[i][0] != ns || out_rows[i][1..5] != key || got_new != expected_new {
            return Err(StepError::Shape("non-deterministic guest KV output"));
        }
    }
    let mut output = Vec::with_capacity(MAX_SLOTS * ROW_WORDS + 2);
    output.extend_from_slice(out_rows.as_flattened());
    output.extend_from_slice(&guest_ctx.gains());

    // Build rolling depth-64 Merkle sibling openings and advance persistent snapshot.
    let updates: Vec<(u64, Word256, Option<Word256>)> =
        ordered.iter().map(|&(_, ns, k, _, new)| (ns, k, new)).collect();
    let (after, mut paths) = store.apply_sorted_rows(&updates)?;
    // Pad inactive path blocks to MAX_SLOTS * (KV_DEPTH + 1) digests so arena layout matches stride.
    paths.resize(MAX_SLOTS * (KV_DEPTH + 1), ZERO);

    Ok(PreparedCall {
        before: store.root(),
        after,
        input,
        output,
        paths,
        manifest,
        rights_cells,
        asset,
        max_slots: MAX_SLOTS,
        max_deltas: MAX_DELTAS,
        active_rows,
        mode,
    })
}

/// Mode 0 (`Bundle`, `"SSQPKTX1"`) intent for a single contract call with zero bearer deltas
/// (e.g., oracle price update, native SOL call, or single-SPL call).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BundleIntent {
    pub caller: Address,
    pub account: Address,
    pub asset: u64,
    pub lamports: i64,
    pub amount: i64,
    pub call_arg: u64,
    /// Touched `(ns, raw_key)` keys in sorted derived-path order (automatically computed by `prepare`
    /// when using `BundleIntent::simulate`).
    pub keys: Vec<(u64, Word256)>,
}

impl BundleIntent {
    /// Discover the exact sorted `(ns, raw_key)` list by simulating the contract method against `store`.
    pub fn from_simulation<const MAX_SLOTS: usize, const MAX_DELTAS: usize>(
        caller: Address,
        account: Address,
        asset: u64,
        lamports: i64,
        amount: i64,
        call_arg: u64,
        slot: u64,
        store: &KvStateStore,
        apply: impl FnOnce(&Context<MAX_DELTAS>, &mut RecordingKv<'_>) -> std::result::Result<(), ContractError>,
    ) -> Result<Self> {
        let probe_ctx = Context::<MAX_DELTAS> {
            tx: ZERO,
            nonce: 0,
            slot,
            account,
            instance: ZERO,
            caller,
            asset,
            lamports,
            amount,
            call_arg,
            mode: TxMode::Bundle,
            num_deltas: 0,
            active_rows: 1,
            deltas_buf: [PortfolioDelta::EMPTY; MAX_DELTAS],
        };
        let mut rec = RecordingKv::new(store);
        apply(&probe_ctx, &mut rec).map_err(|_| StepError::Refused)?;
        if rec.touched.is_empty() || rec.touched.len() > MAX_SLOTS {
            return Err(StepError::Shape("touched KV rows outside 1..=MAX_SLOTS"));
        }
        let mut keys: Vec<(u64, u64, Word256)> = rec
            .touched
            .into_keys()
            .map(|(ns, k)| (derived_key(ns, k)[0], ns, k))
            .collect();
        keys.sort_by_key(|x| x.0);
        if keys.windows(2).any(|w| w[0].0 >= w[1].0) {
            return Err(StepError::Place);
        }
        Ok(Self {
            caller,
            account,
            asset,
            lamports,
            amount,
            call_arg,
            keys: keys.into_iter().map(|(_, ns, k)| (ns, k)).collect(),
        })
    }

    fn params(&self) -> Root {
        [self.asset, self.lamports as u64, self.amount as u64, self.call_arg]
    }

    fn action(&self, max_slots: usize) -> Root {
        let mut words = Vec::with_capacity(5 * max_slots);
        for &(ns, key) in &self.keys {
            words.push(ns);
            words.extend_from_slice(&key);
        }
        words.resize(5 * max_slots, 0);
        h(self.params(), commitment(&words))
    }

    fn moves(&self, sign: i64) -> Moves {
        Moves { asset: self.asset, amount: sign * self.amount, lamports: sign * self.lamports }
    }
}

/// Mode 0 (`Bundle`, `"SSQPKTX1"`) atomic transaction of 1–3 `(caller, contract)` pairs with 0 bearer deltas.
pub struct PortfolioBundle<const MAX_SLOTS: usize> {
    tag: Root,
    calls: Vec<BundleIntent>,
    salt: Root,
}

impl<const MAX_SLOTS: usize> PortfolioBundle<MAX_SLOTS> {
    pub fn new(tag: Root, calls: Vec<BundleIntent>) -> Result<Self> {
        if !(1..=MAX_BUNDLE_PAIRS).contains(&calls.len()) || MAX_SLOTS == 0 || MAX_SLOTS > MAX_SLOTS_LIMIT {
            return Err(StepError::Shape("expected one to three bundle pairs"));
        }
        let mut seen = BTreeSet::new();
        let mut salt = chain(&[[PORTFOLIO_BUNDLE_TAG, calls.len() as u64, 0, 0], tag]);
        for c in &calls {
            if !seen.insert(c.caller)
                || !seen.insert(c.account)
                || c.keys.is_empty()
                || c.keys.len() > MAX_SLOTS
                || (c.asset == 0 && c.amount != 0)
                || c.lamports.unsigned_abs() >= LIMIT
                || c.amount.unsigned_abs() >= LIMIT
            {
                return Err(StepError::Shape("invalid portfolio bundle intent"));
            }
            let path_ids: Vec<u64> = c.keys.iter().map(|&(ns, k)| derived_key(ns, k)[0]).collect();
            if path_ids.windows(2).any(|w| w[0] >= w[1]) {
                return Err(StepError::Shape("bundle keys must be strictly sorted by path index"));
            }
            salt = h(salt, h(h(c.caller, c.account), c.action(MAX_SLOTS)));
        }
        Ok(Self { tag, calls, salt })
    }

    pub fn tx(&self) -> Root {
        tx_of(&self.salt, &[], self.calls.iter().flat_map(|c| [c.caller, c.account]))
    }

    fn manifest(&self, index: usize) -> Vec<u64> {
        let mut words = vec![self.calls.len() as u64, index as u64, 0, 0];
        words.extend(self.tag);
        for c in &self.calls {
            words.extend(c.caller);
            words.extend(c.account);
            words.extend(c.action(MAX_SLOTS));
        }
        words.resize(8 + MAX_BUNDLE_PAIRS * 12, 0);
        words
    }

    fn place(&self, batch: &Batch, index: usize) -> Result<Place> {
        let key = self.calls.get(index).ok_or(StepError::Shape("bundle call index"))?.account;
        let nonce = batch.ledger().get(&key).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?.nonce;
        Ok(Place { key, tx: self.tx(), nonce, slot: batch.ledger().slot, inst: *batch.instance() })
    }

    /// Simulate the contract method and prepare its canonical Mode-0 witness.
    pub fn prepare<const MAX_DELTAS: usize>(
        &self,
        index: usize,
        batch: &Batch,
        store: &KvStateStore,
        apply_rec: impl FnOnce(&Context<MAX_DELTAS>, &mut RecordingKv<'_>) -> std::result::Result<(), ContractError>,
        apply_guest: impl FnOnce(&Context<MAX_DELTAS>, &mut GuestKv<'_, MAX_SLOTS>) -> std::result::Result<(), ContractError>,
    ) -> Result<PreparedCall> {
        let call = self.calls.get(index).ok_or(StepError::Shape("bundle call index"))?;
        let place = self.place(batch, index)?;
        let acct = batch.ledger().get(&call.account).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
        if acct.commitment != wide(&store.root()) {
            return Err(StepError::Refused);
        }
        finalize_prepared::<MAX_SLOTS, MAX_DELTAS>(
            store,
            place,
            call.caller,
            call.asset,
            call.lamports,
            call.amount,
            call.call_arg,
            TxMode::Bundle,
            &[],
            self.manifest(index),
            None,
            apply_rec,
            apply_guest,
        )
    }

    pub fn signing_request(&self, index: usize, batch: &Batch) -> Result<(u64, Root)> {
        let call = self.calls.get(index).ok_or(StepError::Shape("bundle call index"))?;
        let a = batch.ledger().get(&call.caller).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
        let com = narrow(&a.commitment).ok_or(StepError::Refused)?;
        let digest = batch.leg_digest(&self.tx(), &call.caller, &com, &call.moves(-1)).ok_or(StepError::Refused)?;
        Ok((a.nonce, digest))
    }

    pub fn append(&self, batch: &mut Batch, signed: &[(Signature, ProvenLeg)]) -> Result<()> {
        if signed.len() != self.calls.len() {
            return Err(StepError::Refused);
        }
        let mut tx = Transaction { salt: self.salt, ..Transaction::default() };
        for (i, (call, (signature, by))) in self.calls.iter().zip(signed).enumerate() {
            let user = batch.ledger().get(&call.caller).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
            let account = batch.ledger().get(&call.account).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
            let (nonce, digest) = self.signing_request(i, batch)?;
            let s = &by.proof.statement;
            if !sig_ok(&narrow(&user.vk).ok_or(StepError::Refused)?, nonce, &digest, signature)
                || by.key.asset != call.asset
                || wide(&by.key.bound_vk()) != account.vk
                || !by.key.shapes.contains(&by.shape.digest())
                || s.args != by.key.terms
                || wide(&s.pre_root) != account.commitment
                || s.outs.len() != 17
                || s.outs[..3] != [0, call.lamports as u64, call.amount as u64]
                || s.outs[3..] != self.place(batch, i)?.outs()
                || s.outcome != crate::sem_vm::SemOutcome::Ok
            {
                return Err(StepError::Refused);
            }
            by.proof.verify()?;
            tx.legs.push(StepLeg {
                key: call.caller,
                commitment: narrow(&user.commitment).ok_or(StepError::Refused)?,
                moves: call.moves(-1),
                auth: Auth::Signed(signature.clone()),
            });
            tx.legs.push(StepLeg {
                key: call.account,
                commitment: s.settled_root,
                moves: call.moves(1),
                auth: Auth::Claimed,
            });
        }
        batch.try_append(|b| b.transaction(&tx))
    }
}

/// Mode 1 (`Portfolio`, `SignedRights.RightsTx`) multi-asset atomic transaction planner!
///
/// Supports 1–3 `markedKey` bound contracts + 1–3 signers moving up to 32 `OwingPort` bearer
/// asset cells (e.g., Asset A + Asset B + Asset C) in ONE atomic ledger transaction, discharged
/// by `ClosingBook` lane 18 (`Shown::Bound`) + lane 19 (`Shown::Rights`).
pub struct PortfolioRightsPlan {
    /// Signed 64-bit `RightsTx.number` (bound to `ctx.call_arg` in every participating contract!).
    pub number: u64,
    /// Ordered program accounts (sorted strictly by `key[0]`, matching `RightsTx::new`).
    programs: Vec<(Address, Moves)>,
    /// Ordered signer accounts (sorted strictly by `key[0]`, matching `RightsTx::new`).
    signers: Vec<(Address, Moves)>,
    /// Conserved multi-asset bearer cell movements (sorted by `(home, kind)`).
    rights: StepRightsBook,
    fee: u64,
    /// Cached canonical `RightsTx` (built with placeholder commitments; commitments updated on `append`).
    rights_tx: RightsTx,
}

impl PortfolioRightsPlan {
    /// Build a multi-asset portfolio transaction plan over `programs` (contracts), `signers` (users),
    /// and conserved `rights` (`StepRightsBook`).
    ///
    /// Note: `RightsTx::new` sorts `programs` and `signers` strictly by `key[0]` (nonzero, unique)
    /// and sorts `rights` by `(home, kind)`. Because `tx = rights_tx.digest()` depends ONLY on
    /// `(number, owner_keys, rights_deltas, cell_keys, rightsHome)` and NOT on post-commitments,
    /// all contracts can prepare and prove their exact `Place { tx, ... }` before `append`!
    pub fn new(
        number: u64,
        mut programs: Vec<(Address, Moves)>,
        mut signers: Vec<(Address, Moves)>,
        mut rights: StepRightsBook,
        fee: u64,
    ) -> Result<Self> {
        rights.conserved()?;
        rights.0.sort_by_key(|(c, _)| (c.home, c.kind));
        programs.sort_by_key(|(k, _)| k[0]);
        signers.sort_by_key(|(k, _)| k[0]);
        let prog_legs: Vec<StepLeg> = programs
            .iter()
            .map(|&(key, moves)| StepLeg { key, commitment: ZERO, moves, auth: Auth::Claimed })
            .collect();
        let sign_legs: Vec<StepLeg> = signers
            .iter()
            .map(|&(key, moves)| StepLeg { key, commitment: ZERO, moves, auth: Auth::Claimed })
            .collect();
        let rights_tx = RightsTx::new(number, prog_legs, sign_legs, rights.clone(), fee)?;
        Ok(Self { number, programs, signers, rights, fee, rights_tx })
    }

    pub fn tx(&self) -> Root {
        self.rights_tx.digest()
    }

    pub fn salt(&self) -> Root {
        self.rights_tx.salt()
    }

    pub fn owners(&self) -> Vec<Address> {
        self.programs
            .iter()
            .chain(&self.signers)
            .map(|&(k, _)| k)
            .collect()
    }

    /// Ordered multi-asset `OwingPort` deltas for `owner`, matching `SignedRights.rightsOf`.
    pub fn deltas_for(&self, owner: Address) -> Vec<PortfolioDelta> {
        self.rights
            .0
            .iter()
            .filter(|(c, _)| c.owner == owner)
            .map(|(c, delta)| PortfolioDelta { home: c.home, kind: c.kind, delta: *delta })
            .collect()
    }

    /// Build the exact Mode-1 `checkRightsTx` manifest words + 32-cell key vector for `contract`.
    fn manifest_for(&self, contract: Address, caller: Address) -> Result<(Vec<u64>, Vec<Root>)> {
        let owners = self.owners();
        let my_idx = owners
            .iter()
            .position(|&k| k == contract)
            .ok_or(StepError::Shape("contract not an owner of RightsTx"))?;
        let caller_idx = owners
            .iter()
            .position(|&k| k == caller)
            .ok_or(StepError::Shape("caller not an owner of RightsTx"))?;
        if my_idx == caller_idx || owners.len() < 2 || owners.len() > MAX_RIGHTS_OWNERS {
            return Err(StepError::Shape("invalid RightsTx owner indices"));
        }
        let mut cell_keys: Vec<Root> = self.rights.keys().collect();
        let num_cells = cell_keys.len();
        if num_cells == 0 || num_cells > MAX_RIGHTS_CELLS {
            return Err(StepError::Shape("invalid RightsTx cell count"));
        }
        cell_keys.resize(MAX_RIGHTS_CELLS, ZERO);
        // Layout matching Lean `PortfolioKvLeg.checkRightsTx`:
        // cell 0: (num_owners, my_idx)
        // cell 1: (caller_idx, num_cells)
        // cell 2: (number, cells_ptr)  <-- cells_ptr patched when inserting into arena!
        // cell 3: (0, 0)
        // cells 4 + 4*i .. +4: (owner_key[4], owner_rights_digest[4]) for i in 0..4
        let mut words = vec![
            owners.len() as u64,
            my_idx as u64,
            caller_idx as u64,
            num_cells as u64,
            self.number,
            0, // placeholder for cells_ptr (filled in PortfolioProgram::build_arena)
            0,
            0,
        ];
        for i in 0..MAX_RIGHTS_OWNERS {
            if let Some(&o_key) = owners.get(i) {
                words.extend_from_slice(&o_key);
                words.extend_from_slice(&rights_proof::digest_of(&self.rights, &o_key));
            } else {
                words.extend_from_slice(&[0u64; 8]);
            }
        }
        Ok((words, cell_keys))
    }

    /// Simulate `contract`'s Rust method against `store` and build its canonical Mode-1 witness!
    pub fn prepare_contract<const MAX_SLOTS: usize, const MAX_DELTAS: usize>(
        &self,
        contract: Address,
        caller: Address,
        batch: &Batch,
        store: &KvStateStore,
        apply_rec: impl FnOnce(&Context<MAX_DELTAS>, &mut RecordingKv<'_>) -> std::result::Result<(), ContractError>,
        apply_guest: impl FnOnce(&Context<MAX_DELTAS>, &mut GuestKv<'_, MAX_SLOTS>) -> std::result::Result<(), ContractError>,
    ) -> Result<PreparedCall> {
        let &(_, moves) = self
            .programs
            .iter()
            .find(|&&(k, _)| k == contract)
            .ok_or(StepError::Shape("contract not in RightsTx programs"))?;
        let acct = batch.ledger().get(&contract).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
        if acct.commitment != wide(&store.root()) {
            return Err(StepError::Refused);
        }
        let place = Place {
            tx: self.tx(),
            nonce: acct.nonce,
            slot: batch.ledger().slot,
            key: contract,
            inst: *batch.instance(),
        };
        let deltas = self.deltas_for(contract);
        let (manifest, cells) = self.manifest_for(contract, caller)?;
        finalize_prepared::<MAX_SLOTS, MAX_DELTAS>(
            store,
            place,
            caller,
            moves.asset,
            moves.lamports,
            moves.amount,
            self.number,
            TxMode::Portfolio,
            &deltas,
            manifest,
            Some(cells),
            apply_rec,
            apply_guest,
        )
    }

    /// Append this `RightsTx` to `batch` with the exact post-commitments from each contract's
    /// proved `ProvenLeg` (in `self.programs` order!), returning `(rights_tx, tx_claims)`.
    pub fn append(
        &self,
        batch: &mut Batch,
        program_legs: &[&ProvenLeg],
        signer_commitments: &[Root],
    ) -> Result<(RightsTx, Vec<crate::solana_squared::step::claims::Claim>)> {
        if program_legs.len() != self.programs.len() || signer_commitments.len() != self.signers.len() {
            return Err(StepError::Refused);
        }
        let mut prog_steps = Vec::with_capacity(self.programs.len());
        for (&(key, moves), &leg) in self.programs.iter().zip(program_legs) {
            let acct = batch.ledger().get(&key).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
            let place = Place {
                tx: self.tx(),
                nonce: acct.nonce,
                slot: batch.ledger().slot,
                key,
                inst: *batch.instance(),
            };
            let s = &leg.proof.statement;
            if leg.key.asset != moves.asset
                || wide(&leg.key.bound_vk()) != acct.vk
                || !leg.key.shapes.contains(&leg.shape.digest())
                || s.args != leg.key.terms
                || wide(&s.pre_root) != acct.commitment
                || s.outs.len() != 17
                || s.outs[..3] != [0, moves.lamports as u64, moves.amount as u64]
                || s.outs[3..] != place.outs()
                || s.outcome != crate::sem_vm::SemOutcome::Ok
            {
                return Err(StepError::Refused);
            }
            leg.proof.verify()?;
            prog_steps.push(StepLeg { key, commitment: s.settled_root, moves, auth: Auth::Claimed });
        }
        let sign_steps: Vec<StepLeg> = self
            .signers
            .iter()
            .zip(signer_commitments)
            .map(|(&(key, moves), &com)| StepLeg { key, commitment: com, moves, auth: Auth::Claimed })
            .collect();
        let finalized = RightsTx::new(self.number, prog_steps, sign_steps, self.rights.clone(), self.fee)?;
        let from = batch.claims().len();
        finalized.append(batch)?;
        let claims = batch.claims()[from..].to_vec();
        Ok((finalized, claims))
    }

    /// Prove the lane-19 `rightsBook` proof for all signers + bearer cells + `rightsHome`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_rights_lane(
        &self,
        inst: &Root,
        prior_claims_digest: &Root,
        finalized: &RightsTx,
        tx_claims: &[crate::solana_squared::step::claims::Claim],
        program_keys: &[&crate::solana_squared::step::closing::ProvenKey],
        signed: &[Signed],
        rights_shape: crate::verifier_machine::Descriptor,
        seed: [u8; 32],
    ) -> Result<RightsLegs> {
        let proof = rights_proof::prove(
            inst,
            prior_claims_digest,
            finalized,
            tx_claims,
            program_keys,
            signed,
            seed,
        )?;
        Ok(RightsLegs {
            claims: tx_claims.len() - self.programs.len(),
            shape: rights_shape,
            proof,
        })
    }
}

/// Convenience helper: construct a `StepRightsBook` transferring multiple `(home, kind, from, to, amount)`
/// legs atomically in one portfolio transaction.
pub fn multi_asset_transfers(transfers: &[(Address, u64, Address, Address, u64)]) -> Result<StepRightsBook> {
    let mut book = StepRightsBook::default();
    for &(home, kind, from, to, amount) in transfers {
        if amount == 0 || amount >= LIMIT || from == to || from == home || to == home {
            return Err(StepError::Refused);
        }
        book.0.push((OwingPort { home, kind, owner: from }, -(amount as i64)));
        book.0.push((OwingPort { home, kind, owner: to }, amount as i64));
    }
    book.conserved()?;
    Ok(book)
}

#[cfg(test)]
#[path = "portfolio_kv/tests.rs"]
mod tests;

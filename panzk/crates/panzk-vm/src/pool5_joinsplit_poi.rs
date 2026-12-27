//! Law #1 `DRGPOOL5` `2-in / 2-out` gasless `JoinSplit` + zero-wait Association-Set
//! Proof-of-Innocence (`Pool5AssociationProof`, `SLBC` v2 `UniformRowBlock`) over
//! `MicroVoleithProver` (`< 60 ms`) and `UniformPlan` (`ZKU1`).
//!
//! All circuits are authored single-source in Lean 4 (`PanZk.Pool.Pool5JoinSplitAndPoi`),
//! pinned as `.slbc` bytes, and proved/verified strictly through `dsig_slab::slab_circuit` and
//! `dsig_slab::MicroVoleithProver` (zero Rust-constructed word rows).

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dreggference_wire::pool5::{pool5_input_index, DrgPool5Note, Pool5Error, POOL5_QUAD_DEPTH};
use dreggference_wire::pool5_joinsplit::{
    pool5_assoc_clean_leaf, pool5_assoc_gap_leaf, pool5_joinsplit_words, pool5_poi_bus_commit,
    pool5_poi_words, Pool5JoinSplitPublic, Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness,
    POOL5_POI_BUS_SCHEMA_V1, POOL5_POI_BUS_TAG, POOL5_POI_CLEAN_LEAF_TAG, POOL5_POI_GAP_LEAF_TAG,
    POOL5_POI_PUB_WORDS,
};
use dreggference_wire::pool_spend::{quad_node_hash, QuadStep, POOL_HASH_DOMAIN, POOL_NODE_TAG};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{round, State, RC12};
use dsig_field::rng::XofRng;
use dsig_slab::micro_voleith::{
    MicroVoleithError, MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver,
};
use dsig_slab::slab_circuit::{
    prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof,
};

use zeroize::Zeroizing;

use crate::fresh_zk_seed;

/// Lean-emitted compact `SLBC` v2 bytes for `pool5AssociationProofCircuit 2` (`16` leaves,
/// `2,397` words, `1` `UniformRowBlock`, `89 KiB`).
pub const POOL5_POI_D2_SLBC: &[u8] = include_bytes!("../../panzk-zkvm/descriptors/pool5_poi_d2.slbc");

/// Lean-emitted compact `SLBC` v2 bytes for `pool5AssociationProofCircuit 6` (`4,096` leaves,
/// `5,157` words, `1` `UniformRowBlock`, `109 KiB`).
pub const POOL5_POI_D6_SLBC: &[u8] = include_bytes!("../../panzk-zkvm/descriptors/pool5_poi_d6.slbc");

/// Lean-emitted compact `SLBC` v2 bytes for `pool5AssociationProofCircuit 12` (`16,777,216` leaves,
/// `9,297` words, `1` `UniformRowBlock`, `140 KiB`).
pub const POOL5_POI_D12_SLBC: &[u8] = include_bytes!("../../panzk-zkvm/descriptors/pool5_poi_d12.slbc");

/// Lean-emitted `SLBC` bytes for `pool5JoinSplitCircuit 2` (`6,092` words, `6,054` AND rows, `42`
/// public words) for direct `MicroVoleithProver` / `UniformPlan` proving.
pub const POOL5_JOINSPLIT_D2_SLBC: &[u8] = include_bytes!("../../panzk-zkvm/descriptors/pool5_joinsplit_d2.slbc");

const POI_MV_CONTEXT: &[u8] = b"panzk-zkvm/pool5-poi/v1";
const JS_MV_CONTEXT: &[u8] = b"panzk-zkvm/pool5-joinsplit/v1";

static POI_CIRC_D2: OnceLock<LoadedSlabCircuit> = OnceLock::new();
static POI_CIRC_D6: OnceLock<LoadedSlabCircuit> = OnceLock::new();
static POI_CIRC_D12: OnceLock<LoadedSlabCircuit> = OnceLock::new();
static JS_CIRC_D2: OnceLock<LoadedSlabCircuit> = OnceLock::new();

/// Errors raised by `Pool5` Association-Set Proof-of-Innocence & JoinSplit proving/verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pool5PoiError {
    UnsupportedDepth(usize),
    InvalidMode(u64),
    LeafIndexOutOfRange,
    TreeFull,
    DepositSanctioned(u64),
    NotInCleanSet,
    InvalidGap,
    PathMismatch,
    BusLinkMismatch,
    RelayerTermsMismatch,
    Pool5(Pool5Error),
    MicroVoleith(MicroVoleithError),
    SlabCircuit(SlabCircuitError),
    OsEntropy,
    /// The two association statements of one receipt name different depths, scopes or roots, or
    /// the receipt is not a two-member batch under the pool's association key.
    AssociationPairMismatch,
    /// The SBF verifier's host check refused the receipt with this code.
    SbfVerify(u32),
    /// The banked prover made no receipt: a tier the Solana verifier does not take, or traces
    /// that do not satisfy the circuit.
    SbfProve,
}

impl From<Pool5Error> for Pool5PoiError {
    fn from(e: Pool5Error) -> Self {
        Self::Pool5(e)
    }
}

impl From<MicroVoleithError> for Pool5PoiError {
    fn from(e: MicroVoleithError) -> Self {
        Self::MicroVoleith(e)
    }
}

impl From<SlabCircuitError> for Pool5PoiError {
    fn from(e: SlabCircuitError) -> Self {
        Self::SlabCircuit(e)
    }
}

/// Supported 4-ary `Pool5AssociationProof` tree depths (`d = 2`, `d = 6`, `d = 12`).
pub fn loaded_poi_circuit(depth: usize) -> Result<&'static LoadedSlabCircuit, Pool5PoiError> {
    match depth {
        2 => Ok(POI_CIRC_D2.get_or_init(|| {
            LoadedSlabCircuit::from_slbc_bytes(POOL5_POI_D2_SLBC)
                .expect("embedded Lean pool5_poi_d2.slbc must decode")
        })),
        6 => Ok(POI_CIRC_D6.get_or_init(|| {
            LoadedSlabCircuit::from_slbc_bytes(POOL5_POI_D6_SLBC)
                .expect("embedded Lean pool5_poi_d6.slbc must decode")
        })),
        12 => Ok(POI_CIRC_D12.get_or_init(|| {
            LoadedSlabCircuit::from_slbc_bytes(POOL5_POI_D12_SLBC)
                .expect("embedded Lean pool5_poi_d12.slbc must decode")
        })),
        other => Err(Pool5PoiError::UnsupportedDepth(other)),
    }
}

/// Loaded Lean-emitted `pool5JoinSplitCircuit 2` `SLBC` descriptor.
pub fn loaded_joinsplit_d2_circuit() -> &'static LoadedSlabCircuit {
    JS_CIRC_D2.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(POOL5_JOINSPLIT_D2_SLBC)
            .expect("embedded Lean pool5_joinsplit_d2.slbc must decode")
    })
}

/// Public Proof-of-Innocence verification mode matching `PanZk.Pool.Pool5JoinSplitAndPoi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum PoiMode {
    /// Prove inclusion of `(deposit_leaf_idx, note_cm)` in `clean_assoc_root`.
    CleanInclusion = 0,
    /// Prove non-membership in `bad_gap_root` via `(bad_gap_lo < deposit_leaf_idx + 1 < bad_gap_hi)`.
    BadGapExclusion = 1,
    /// Prove BOTH clean-set inclusion AND bad-deposits sorted-gap exclusion in one proof.
    Both = 2,
}

impl PoiMode {
    pub const fn as_u64(self) -> u64 {
        self as u64
    }

    pub const fn requires_clean(self) -> bool {
        matches!(self, Self::CleanInclusion | Self::Both)
    }

    pub const fn requires_gap(self) -> bool {
        matches!(self, Self::BadGapExclusion | Self::Both)
    }
}

#[inline]
fn bytes32_to_words(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

#[inline]
fn carry_word(a: u64, b: u64, cin: bool) -> u64 {
    let mut c = 0u64;
    let mut carry = u64::from(cin);
    for i in 0..64 {
        let ai = (a >> i) & 1;
        let bi = (b >> i) & 1;
        let out = (ai & bi) | (carry & (ai ^ bi));
        c |= out << i;
        carry = out;
    }
    c
}

/// Absorb `tag || body` (`<= 135 B`) into one padded `TurboSHAKE256` (`0x1F`) block, fill
/// `trace[slot_base..slot_base + 325]` with all `13 × 25` `Keccak-p[1600,12]` state limbs, and
/// return the squeezed `32 B` digest.
fn fill_keccak_slot_bytes(trace: &mut [u64], slot_base: usize, tag: &[u8], body: &[u8]) -> [u8; 32] {
    let len = tag.len() + body.len();
    assert!(len <= 135, "1-block TurboSHAKE256 preimage exceeded 135 B ({len})");
    let mut blk = [0u8; 200];
    blk[..tag.len()].copy_from_slice(tag);
    blk[tag.len()..len].copy_from_slice(body);
    blk[len] ^= POOL_HASH_DOMAIN;
    blk[135] ^= 0x80;
    let mut st: State = [0u64; 25];
    for i in 0..25 {
        st[i] = u64::from_le_bytes(blk[8 * i..8 * i + 8].try_into().unwrap());
    }
    trace[slot_base..slot_base + 25].copy_from_slice(&st);
    for (r_idx, &rc) in RC12.iter().enumerate() {
        round(&mut st, rc);
        let off = slot_base + (r_idx + 1) * 25;
        trace[off..off + 25].copy_from_slice(&st);
    }
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }
    out
}

/// Sparse 4-ary `TurboSHAKE256` Merkle tree shared by [`CleanAssociationTree`] and
/// [`BadDepositGapTree`], matching `PanZk.Pool.Pool5Spend.pool5Root`.
#[derive(Clone, Debug)]
struct SparseQuadTree {
    depth: usize,
    nodes: BTreeMap<(usize, u64), [u8; 32]>,
    zeros: Vec<[u8; 32]>,
}

impl SparseQuadTree {
    fn new(depth: usize) -> Result<Self, Pool5PoiError> {
        if depth == 0 || depth > POOL5_QUAD_DEPTH {
            return Err(Pool5PoiError::UnsupportedDepth(depth));
        }
        let mut zeros = vec![[0u8; 32]; depth + 1];
        for l in 0..depth {
            zeros[l + 1] = quad_node_hash(&[zeros[l]; 4]);
        }
        Ok(Self {
            depth,
            nodes: BTreeMap::new(),
            zeros,
        })
    }

    fn capacity(&self) -> u64 {
        1u64 << (2 * self.depth)
    }

    fn root(&self) -> [u8; 32] {
        self.node(self.depth, 0)
    }

    fn node(&self, level: usize, idx: u64) -> [u8; 32] {
        self.nodes
            .get(&(level, idx))
            .copied()
            .unwrap_or(self.zeros[level])
    }

    fn set_leaf(&mut self, slot: u64, leaf: [u8; 32]) -> Result<(), Pool5PoiError> {
        if slot >= self.capacity() {
            return Err(Pool5PoiError::LeafIndexOutOfRange);
        }
        self.nodes.insert((0, slot), leaf);
        let mut idx = slot;
        for lvl in 0..self.depth {
            let parent = idx >> 2;
            let base = parent << 2;
            let h = quad_node_hash(&[
                self.node(lvl, base),
                self.node(lvl, base + 1),
                self.node(lvl, base + 2),
                self.node(lvl, base + 3),
            ]);
            self.nodes.insert((lvl + 1, parent), h);
            idx = parent;
        }
        Ok(())
    }

    fn path(&self, slot: u64) -> Result<Vec<QuadStep>, Pool5PoiError> {
        if slot >= self.capacity() {
            return Err(Pool5PoiError::LeafIndexOutOfRange);
        }
        let mut steps = Vec::with_capacity(self.depth);
        let mut idx = slot;
        for lvl in 0..self.depth {
            let pos = (idx & 3) as u8;
            let base = idx & !3;
            let mut siblings = [[0u8; 32]; 3];
            let mut s = 0usize;
            for p in 0..4u64 {
                if p as u8 != pos {
                    siblings[s] = self.node(lvl, base + p);
                    s += 1;
                }
            }
            steps.push(QuadStep {
                position: pos,
                siblings,
            });
            idx >>= 2;
        }
        Ok(steps)
    }
}

/// User/venue-curated 4-ary Merkle accumulator of clean deposits `(deposit_leaf_idx, note_cm)`.
#[derive(Clone, Debug)]
pub struct CleanAssociationTree {
    tree: SparseQuadTree,
    next_slot: u64,
    index: BTreeMap<(u64, [u8; 32]), u64>,
}

impl CleanAssociationTree {
    pub fn new(depth: usize) -> Result<Self, Pool5PoiError> {
        Ok(Self {
            tree: SparseQuadTree::new(depth)?,
            next_slot: 0,
            index: BTreeMap::new(),
        })
    }

    pub fn depth(&self) -> usize {
        self.tree.depth
    }

    pub fn root(&self) -> [u8; 32] {
        self.tree.root()
    }

    /// Admit a clean deposit `(deposit_leaf_idx, note_cm)` and return its slot in `cleanAssocRoot`.
    pub fn insert_clean(
        &mut self,
        deposit_leaf_idx: u64,
        note_cm: [u8; 32],
    ) -> Result<u64, Pool5PoiError> {
        if let Some(&slot) = self.index.get(&(deposit_leaf_idx, note_cm)) {
            return Ok(slot);
        }
        let slot = self.next_slot;
        if slot >= self.tree.capacity() {
            return Err(Pool5PoiError::TreeFull);
        }
        let leaf = pool5_assoc_clean_leaf(deposit_leaf_idx, &note_cm);
        self.tree.set_leaf(slot, leaf)?;
        self.index.insert((deposit_leaf_idx, note_cm), slot);
        self.next_slot += 1;
        Ok(slot)
    }

    /// Lookup `(assoc_leaf_idx, merkle_path)` for a clean deposit.
    pub fn inclusion_proof(
        &self,
        deposit_leaf_idx: u64,
        note_cm: [u8; 32],
    ) -> Result<(u64, Vec<QuadStep>), Pool5PoiError> {
        let &slot = self
            .index
            .get(&(deposit_leaf_idx, note_cm))
            .ok_or(Pool5PoiError::NotInCleanSet)?;
        Ok((slot, self.tree.path(slot)?))
    }
}

/// Sorted-gap 4-ary bad-deposits tree (`SortedGapNft`-style) partitioning `(0, u64::MAX)` over
/// shifted deposit keys `key = deposit_leaf_idx + 1` (so even `deposit_leaf_idx = 0` fits cleanly
/// inside `(0, bad_gap_hi)`!).
#[derive(Clone, Debug)]
pub struct BadDepositGapTree {
    tree: SparseQuadTree,
    /// Map `lo -> (hi, slot_idx)` for every active open gap `(lo, hi)`.
    gaps: BTreeMap<u64, (u64, u64)>,
    next_slot: u64,
}

impl BadDepositGapTree {
    /// Initialize an empty bad-deposits tree with genesis gap `(0, u64::MAX)` at slot `0`.
    pub fn new(depth: usize) -> Result<Self, Pool5PoiError> {
        let mut tree = SparseQuadTree::new(depth)?;
        tree.set_leaf(0, pool5_assoc_gap_leaf(0, u64::MAX))?;
        let mut gaps = BTreeMap::new();
        gaps.insert(0, (u64::MAX, 0));
        Ok(Self {
            tree,
            gaps,
            next_slot: 1,
        })
    }

    pub fn depth(&self) -> usize {
        self.tree.depth
    }

    pub fn root(&self) -> [u8; 32] {
        self.tree.root()
    }

    /// Mark `deposit_leaf_idx` as sanctioned/bad by splitting its enclosing gap `(lo, hi)` into
    /// `(lo, key)` (updated in-place) and `(key, hi)` (appended at `next_slot`), where
    /// `key = deposit_leaf_idx + 1`.
    pub fn sanction_deposit(&mut self, deposit_leaf_idx: u64) -> Result<(), Pool5PoiError> {
        let key = deposit_leaf_idx
            .checked_add(1)
            .ok_or(Pool5PoiError::LeafIndexOutOfRange)?;
        if key == u64::MAX {
            return Err(Pool5PoiError::LeafIndexOutOfRange);
        }
        let (&lo, &(hi, slot)) = self
            .gaps
            .range(..key)
            .next_back()
            .ok_or(Pool5PoiError::InvalidGap)?;
        if !(lo < key && key < hi) {
            return Err(Pool5PoiError::DepositSanctioned(deposit_leaf_idx));
        }
        let new_slot = self.next_slot;
        if new_slot >= self.tree.capacity() {
            return Err(Pool5PoiError::TreeFull);
        }
        self.tree.set_leaf(slot, pool5_assoc_gap_leaf(lo, key))?;
        self.tree.set_leaf(new_slot, pool5_assoc_gap_leaf(key, hi))?;
        self.gaps.insert(lo, (key, slot));
        self.gaps.insert(key, (hi, new_slot));
        self.next_slot += 1;
        Ok(())
    }

    /// Find the unique non-membership gap `(bad_gap_lo, bad_gap_hi, gap_slot_idx, path)` proving
    /// `bad_gap_lo < deposit_leaf_idx + 1 < bad_gap_hi`. Refuses any sanctioned deposit!
    pub fn exclusion_proof(
        &self,
        deposit_leaf_idx: u64,
    ) -> Result<(u64, u64, u64, Vec<QuadStep>), Pool5PoiError> {
        let key = deposit_leaf_idx
            .checked_add(1)
            .ok_or(Pool5PoiError::LeafIndexOutOfRange)?;
        let (&lo, &(hi, slot)) = self
            .gaps
            .range(..key)
            .next_back()
            .ok_or(Pool5PoiError::DepositSanctioned(deposit_leaf_idx))?;
        if !(lo < key && key < hi) {
            return Err(Pool5PoiError::DepositSanctioned(deposit_leaf_idx));
        }
        Ok((lo, hi, slot, self.tree.path(slot)?))
    }
}

/// Public statement (`18` `u64` words) of `PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5PoiPublic {
    pub pool_scope: [u8; 32],
    pub bus_schema: u64,
    pub poi_link_commit: [u8; 32],
    pub clean_assoc_root: [u8; 32],
    pub bad_gap_root: [u8; 32],
    pub mode: PoiMode,
}

impl Pool5PoiPublic {
    /// Canonical `18` public `u64` words matching `Pool5PoiPubWires.toPubIo`.
    pub fn public_words(&self) -> [u64; POOL5_POI_PUB_WORDS] {
        let mut out = [0u64; POOL5_POI_PUB_WORDS];
        out[0..4].copy_from_slice(&bytes32_to_words(&self.pool_scope));
        out[4] = self.bus_schema;
        out[5..9].copy_from_slice(&bytes32_to_words(&self.poi_link_commit));
        out[9..13].copy_from_slice(&bytes32_to_words(&self.clean_assoc_root));
        out[13..17].copy_from_slice(&bytes32_to_words(&self.bad_gap_root));
        out[17] = self.mode.as_u64();
        out
    }
}

/// Complete witness of a zero-wait `Pool5AssociationProof` matching
/// `PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofM`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5PoiWitness {
    pub depth: usize,
    pub pool_scope: [u8; 32],
    pub bus_schema: u64,
    pub clean_assoc_root: [u8; 32],
    pub bad_gap_root: [u8; 32],
    pub mode: PoiMode,
    /// `true` iff this links to a zero-value dummy JoinSplit input (`dummyFlag = 1` inside
    /// `DRGLINK/BUS/v1` `poi_link_commit`); passes cleanly without revealing dummy vs real!
    pub is_dummy: bool,
    pub note_cm: [u8; 32],
    /// The deposit's tree position. The link and the trace hash its leaf-index word,
    /// `pool5_input_index(deposit_leaf_idx, is_dummy)`, as the JoinSplit input does.
    pub deposit_leaf_idx: u64,
    pub bus_salt: [u8; 32],
    /// Clean association-set leaf slot & 4-ary Merkle path (used when `!is_dummy && mode.requires_clean()`).
    pub assoc_leaf_idx: u64,
    pub clean_path: Vec<QuadStep>,
    /// Sorted-gap bad-deposits interval `(bad_gap_lo < deposit_leaf_idx + 1 < bad_gap_hi)` & path
    /// (used when `!is_dummy && mode.requires_gap()`).
    pub bad_gap_lo: u64,
    pub bad_gap_hi: u64,
    pub gap_slot_idx: u64,
    pub gap_path: Vec<QuadStep>,
}

impl Pool5PoiWitness {
    /// Construct a PoI witness for a zero-value dummy JoinSplit slot (binds `dummyFlag = 1` inside
    /// `DRGLINK/BUS/v1` and passes all modes cleanly in zero knowledge). `dummy_leaf_idx` is the
    /// dummy input's tree position.
    pub fn dummy_for_joinsplit(
        depth: usize,
        pool_scope: [u8; 32],
        clean_assoc_root: [u8; 32],
        bad_gap_root: [u8; 32],
        mode: PoiMode,
        dummy_note_cm: [u8; 32],
        dummy_leaf_idx: u64,
        bus_salt: [u8; 32],
    ) -> Self {
        let zero_path = vec![
            QuadStep {
                position: 0,
                siblings: [[0u8; 32]; 3],
            };
            depth
        ];
        Self {
            depth,
            pool_scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root,
            bad_gap_root,
            mode,
            is_dummy: true,
            note_cm: dummy_note_cm,
            deposit_leaf_idx: dummy_leaf_idx,
            bus_salt,
            assoc_leaf_idx: 0,
            clean_path: zero_path.clone(),
            bad_gap_lo: 0,
            bad_gap_hi: 0,
            gap_slot_idx: 0,
            gap_path: zero_path,
        }
    }

    /// Synthesize `(Pool5PoiPublic, witness_trace)` matching `pool5AssociationProofM(self.depth)`
    /// word-for-word (including the contiguous `UniformRowBlock` Keccak bank).
    pub fn build_statement_and_trace(&self) -> Result<(Pool5PoiPublic, Vec<u64>), Pool5PoiError> {
        let d = self.depth;
        let _ = loaded_poi_circuit(d)?;
        let max_idx = 1u64 << (2 * d);
        if self.assoc_leaf_idx >= max_idx || self.gap_slot_idx >= max_idx {
            return Err(Pool5PoiError::LeafIndexOutOfRange);
        }
        if self.clean_path.len() != d || self.gap_path.len() != d {
            return Err(Pool5PoiError::PathMismatch);
        }
        // The word the JoinSplit input hashes: the position, with bit 63 set for a dummy.
        let deposit = pool5_input_index(self.deposit_leaf_idx, self.is_dummy);
        let deposit_key = deposit
            .checked_add(1)
            .ok_or(Pool5PoiError::LeafIndexOutOfRange)?;

        let need_clean = !self.is_dummy && self.mode.requires_clean();
        let need_gap = !self.is_dummy && self.mode.requires_gap();
        if need_gap && !(self.bad_gap_lo < deposit_key && deposit_key < self.bad_gap_hi) {
            return Err(Pool5PoiError::DepositSanctioned(self.deposit_leaf_idx));
        }

        let poi_link_commit = pool5_poi_bus_commit(
            self.bus_schema,
            &self.note_cm,
            deposit,
            &self.pool_scope,
            self.is_dummy,
            &self.bus_salt,
        );
        let stmt = Pool5PoiPublic {
            pool_scope: self.pool_scope,
            bus_schema: self.bus_schema,
            poi_link_commit,
            clean_assoc_root: self.clean_assoc_root,
            bad_gap_root: self.bad_gap_root,
            mode: self.mode,
        };

        let total_words = pool5_poi_words(d);
        let keccak_slots = 3 + 2 * d;
        let keccak_base = POOL5_POI_PUB_WORDS;
        let mut trace = vec![0u64; total_words];

        // 1. Public statement (`0..18`):
        trace[0..POOL5_POI_PUB_WORDS].copy_from_slice(&stmt.public_words());

        // 2. Contiguous `UniformRowBlock` Keccak bank (`keccak_base .. keccak_base + keccak_slots * 325`)
        //    and private cursor starting immediately after the bank:
        let mut cur = keccak_base + keccak_slots * 325;
        let push_u64 = |tr: &mut [u64], cur: &mut usize, v: u64| {
            tr[*cur] = v;
            *cur += 1;
        };
        let push32 = |tr: &mut [u64], cur: &mut usize, b: &[u8; 32]| {
            let ws = bytes32_to_words(b);
            tr[*cur..*cur + 4].copy_from_slice(&ws);
            *cur += 4;
        };

        // 2a. Mode & dummy masks (`mInc, mExc, mBoth, isDummyMask, dummyFlag, needClean, needGap`):
        let m_inc = if self.mode == PoiMode::CleanInclusion { u64::MAX } else { 0 };
        let m_exc = if self.mode == PoiMode::BadGapExclusion { u64::MAX } else { 0 };
        let m_both = if self.mode == PoiMode::Both { u64::MAX } else { 0 };
        let is_dummy_mask = if self.is_dummy { u64::MAX } else { 0 };
        let dummy_flag = u64::from(self.is_dummy);
        let need_clean_mask = (!is_dummy_mask) & (m_inc ^ m_both);
        let need_gap_mask = (!is_dummy_mask) & (m_exc ^ m_both);
        push_u64(&mut trace, &mut cur, m_inc);
        push_u64(&mut trace, &mut cur, m_exc);
        push_u64(&mut trace, &mut cur, m_both);
        push_u64(&mut trace, &mut cur, is_dummy_mask);
        push_u64(&mut trace, &mut cur, dummy_flag);
        push_u64(&mut trace, &mut cur, need_clean_mask);
        push_u64(&mut trace, &mut cur, need_gap_mask);

        // 2b. Deposit witness & `DRGLINK/BUS/v1` binding (Keccak slot 0):
        push32(&mut trace, &mut cur, &self.note_cm);
        push_u64(&mut trace, &mut cur, deposit);
        push32(&mut trace, &mut cur, &self.bus_salt);
        let mut poi_body = [0u8; 120];
        poi_body[0..8].copy_from_slice(&self.bus_schema.to_le_bytes());
        poi_body[8..40].copy_from_slice(&self.note_cm);
        poi_body[40..48].copy_from_slice(&deposit.to_le_bytes());
        poi_body[48..80].copy_from_slice(&self.pool_scope);
        poi_body[80..88].copy_from_slice(&dummy_flag.to_le_bytes());
        poi_body[88..120].copy_from_slice(&self.bus_salt);
        let poi_calc = fill_keccak_slot_bytes(&mut trace, keccak_base, POOL5_POI_BUS_TAG, &poi_body);
        debug_assert_eq!(poi_calc, poi_link_commit);

        // 2c. Branch A: Clean association-set inclusion (slot 1 + slots `2 ..< 2 + d`):
        push_u64(&mut trace, &mut cur, self.assoc_leaf_idx);
        let mut clean_body = [0u8; 40];
        clean_body[0..8].copy_from_slice(&deposit.to_le_bytes());
        clean_body[8..40].copy_from_slice(&self.note_cm);
        let mut running_clean = fill_keccak_slot_bytes(
            &mut trace,
            keccak_base + 325,
            POOL5_POI_CLEAN_LEAF_TAG,
            &clean_body,
        );
        for (t, step) in self.clean_path.iter().enumerate() {
            let expected_pos = ((self.assoc_leaf_idx >> (2 * t)) & 3) as u8;
            if (step.position & 3) != expected_pos {
                return Err(Pool5PoiError::PathMismatch);
            }
            for p in 0..4u8 {
                push_u64(&mut trace, &mut cur, if p == expected_pos { u64::MAX } else { 0 });
            }
            let children = step.children(&running_clean);
            let mut nd_body = [0u8; 128];
            for (p, child) in children.iter().enumerate() {
                push32(&mut trace, &mut cur, child);
                nd_body[32 * p..32 * (p + 1)].copy_from_slice(child);
            }
            running_clean = fill_keccak_slot_bytes(
                &mut trace,
                keccak_base + (2 + t) * 325,
                POOL_NODE_TAG,
                &nd_body,
            );
        }
        if need_clean && running_clean != self.clean_assoc_root {
            return Err(Pool5PoiError::NotInCleanSet);
        }

        // 2d. Branch B: Sorted-gap bad-deposits exclusion (slot `2 + d` + slots `3 + d ..< 3 + 2 * d`):
        push_u64(&mut trace, &mut cur, 1);
        push_u64(&mut trace, &mut cur, deposit_key);
        push_u64(&mut trace, &mut cur, self.bad_gap_lo);
        push_u64(&mut trace, &mut cur, self.bad_gap_hi);
        // Carry words for `assertGatedLtW needGap badGapLo depositKey` and `depositKey badGapHi`:
        push_u64(&mut trace, &mut cur, carry_word(self.bad_gap_lo, !deposit_key, true));
        push_u64(&mut trace, &mut cur, carry_word(deposit_key, !self.bad_gap_hi, true));
        push_u64(&mut trace, &mut cur, self.gap_slot_idx);
        let mut gap_body = [0u8; 16];
        gap_body[0..8].copy_from_slice(&self.bad_gap_lo.to_le_bytes());
        gap_body[8..16].copy_from_slice(&self.bad_gap_hi.to_le_bytes());
        let mut running_gap = fill_keccak_slot_bytes(
            &mut trace,
            keccak_base + (2 + d) * 325,
            POOL5_POI_GAP_LEAF_TAG,
            &gap_body,
        );
        for (t, step) in self.gap_path.iter().enumerate() {
            let expected_pos = ((self.gap_slot_idx >> (2 * t)) & 3) as u8;
            if (step.position & 3) != expected_pos {
                return Err(Pool5PoiError::PathMismatch);
            }
            for p in 0..4u8 {
                push_u64(&mut trace, &mut cur, if p == expected_pos { u64::MAX } else { 0 });
            }
            let children = step.children(&running_gap);
            let mut nd_body = [0u8; 128];
            for (p, child) in children.iter().enumerate() {
                push32(&mut trace, &mut cur, child);
                nd_body[32 * p..32 * (p + 1)].copy_from_slice(child);
            }
            running_gap = fill_keccak_slot_bytes(
                &mut trace,
                keccak_base + (3 + d + t) * 325,
                POOL_NODE_TAG,
                &nd_body,
            );
        }
        if need_gap && running_gap != self.bad_gap_root {
            return Err(Pool5PoiError::InvalidGap);
        }

        debug_assert_eq!(cur, total_words);
        Ok((stmt, trace))
    }
}

/// Prove zero-wait `Pool5AssociationProof` via `MicroVoleithProver` (`< 60 ms`) using OS
/// `/dev/urandom` CSPRNG entropy.
pub fn prove_poi_micro_voleith(
    wit: &Pool5PoiWitness,
    profile: MicroVoleithProfile,
) -> Result<(Pool5PoiPublic, MicroVoleithProof), Pool5PoiError> {
    let circ = loaded_poi_circuit(wit.depth)?;
    let (stmt, trace) = wit.build_statement_and_trace()?;
    let pub_io = stmt.public_words();
    let proof = MicroVoleithProver::prove_slab_circuit(profile, circ, &pub_io, &trace, POI_MV_CONTEXT)?;
    Ok((stmt, proof))
}

/// Verify a `MicroVoleithProver` zero-wait `Pool5AssociationProof` against the Lean `SLBC` v2 VK.
pub fn verify_poi_micro_voleith(
    depth: usize,
    stmt: &Pool5PoiPublic,
    profile: MicroVoleithProfile,
    proof: &MicroVoleithProof,
) -> Result<(), Pool5PoiError> {
    let circ = loaded_poi_circuit(depth)?;
    let pub_io = stmt.public_words();
    MicroVoleithProver::verify_slab_circuit(profile, circ, &pub_io, POI_MV_CONTEXT, proof)?;
    Ok(())
}

/// Prove zero-wait `Pool5AssociationProof` under hiding `UniformPlan` (`ZKU1`)
/// under the randomness of `crate::fresh_zk_seed`, bound to the statement and the witness: here OS
/// `/dev/urandom` entropy mixed with `caller_entropy`; in the browser wallet's prover
/// (`dreggference/web/wallet-ext/prover-wasm`), which includes this file, the job's WebCrypto bytes.
pub fn prove_poi_uniform(
    wit: &Pool5PoiWitness,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<(Pool5PoiPublic, SlabCircuitProof), Pool5PoiError> {
    let circ = loaded_poi_circuit(wit.depth)?;
    let (stmt, trace) = wit.build_statement_and_trace()?;
    let pub_io = stmt.public_words();
    let trace = Zeroizing::new(trace);
    let public: Vec<u8> = pub_io.iter().flat_map(|w| w.to_le_bytes()).collect();
    let seed = fresh_zk_seed(POI_MV_CONTEXT, caller_entropy).map_err(|_| Pool5PoiError::OsEntropy)?;
    let mut rng = XofRng::bound(seed, b"panzk-zkvm/pool5-poi/proof/v1", &[&public], &[&trace]);
    let proof = prove_slab_circuit(circ, &pub_io, &trace, POI_MV_CONTEXT, profile, dsig_binfield::Destination::Chain, &mut rng)?;
    Ok((stmt, proof))
}

/// Verify a hiding `UniformPlan` (`ZKU1`) `Pool5AssociationProof`.
pub fn verify_poi_uniform(
    depth: usize,
    stmt: &Pool5PoiPublic,
    profile: BinZkProfile,
    proof: &SlabCircuitProof,
) -> Result<(), Pool5PoiError> {
    let circ = loaded_poi_circuit(depth)?;
    let pub_io = stmt.public_words();
    verify_slab_circuit(circ, &pub_io, POI_MV_CONTEXT, profile, dsig_binfield::Destination::Chain, proof)?;
    Ok(())
}

/// The association circuit at `depth` (2 or 6) as a key of the `dsig_solana_sbf` verifier:
/// `(vk_payload, native key digest)` of the banked form of the Lean circuit with its Keccak bank
/// unrolled (`dreggference_wire::pool5_association::pool5_association_sbf_vk`). A trace from
/// [`Pool5PoiWitness::build_statement_and_trace`] proves it after the bank map moves it
/// (`dreggference_wire::pool5_banked`). A pool pins the digest at initialisation
/// (`InitPool5Args::association_vk_digest`); `VERIFY_POOL5_ASSOCIATION` (`121`) accepts receipts
/// under that key only.
pub fn pool5_association_sbf_vk(depth: usize) -> Result<(&'static [u8], [u8; 32]), Pool5PoiError> {
    dreggference_wire::pool5_association::pool5_association_sbf_vk(depth)
        .ok_or(Pool5PoiError::UnsupportedDepth(depth))
}

/// Prove the association statements of one JoinSplit's two inputs, input 0 then input 1, as one
/// batch for the `dsig_solana_sbf` verifier. Both witnesses must be mode `Both` for the same
/// depth, scope and root pair. The receipt's statements root is
/// `dreggference_wire::pool5_association::association_statements_root` of their two links, which
/// is what opcode `121` rebuilds. `entropy` must be fresh and nonzero (the browser passes
/// WebCrypto bytes).
pub fn prove_pool5_association_sbf(
    witnesses: [&Pool5PoiWitness; 2],
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<dsig_solana_wire::prover::ProvedSlab, Pool5PoiError> {
    let [w0, w1] = witnesses;
    if w0.mode != PoiMode::Both || w1.mode != PoiMode::Both {
        let other = if w0.mode != PoiMode::Both { w0.mode } else { w1.mode };
        return Err(Pool5PoiError::InvalidMode(other.as_u64()));
    }
    if (w0.depth, w0.pool_scope, w0.clean_assoc_root, w0.bad_gap_root)
        != (w1.depth, w1.pool_scope, w1.clean_assoc_root, w1.bad_gap_root)
    {
        return Err(Pool5PoiError::AssociationPairMismatch);
    }
    if *entropy == [0u8; 32] {
        return Err(Pool5PoiError::OsEntropy);
    }
    pool5_association_sbf_vk(w0.depth)?;
    let mut traces = Vec::with_capacity(2);
    let mut words = Vec::with_capacity(2);
    for w in [w0, w1] {
        let (stmt, trace) = w.build_statement_and_trace()?;
        traces.push(trace);
        words.push(stmt.public_words().iter().enumerate().map(|(i, &v)| (i as u16, v)).collect::<Vec<_>>());
    }
    let trace_refs: Vec<&[u64]> = traces.iter().map(Vec::as_slice).collect();
    let word_refs: Vec<&[(u16, u64)]> = words.iter().map(Vec::as_slice).collect();
    dreggference_wire::pool5_banked::prove_banked_sbf(
        dreggference_wire::pool5_banked::BankedCircuit::Association,
        w0.depth,
        &trace_refs,
        &word_refs,
        tier,
        entropy,
    )
    .ok_or(Pool5PoiError::SbfProve)
}

/// What opcode `121` checks of an association receipt, run on the host: the circuit at `depth` is
/// the pool's pinned key `pool_key`, the receipt is a two-member batch under it, its statements
/// root is that of `(pool_scope, links, clean_root, bad_gap_root)`, and the proof verifies at
/// `min_tier` or above.
#[allow(clippy::too_many_arguments)]
pub fn verify_pool5_association_sbf(
    depth: usize,
    pool_key: &[u8; 32],
    pool_scope: &[u8; 32],
    links: &[[u8; 32]; 2],
    clean_root: &[u8; 32],
    bad_gap_root: &[u8; 32],
    min_tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    proved: &dsig_solana_wire::prover::ProvedSlab,
) -> Result<(), Pool5PoiError> {
    use dreggference_wire::pool5_association::association_statements_root;
    let (vk, digest) = pool5_association_sbf_vk(depth)?;
    if digest != *pool_key || proved.vk_digest != digest || proved.batch_count != 2 {
        return Err(Pool5PoiError::AssociationPairMismatch);
    }
    if proved.statements_root != association_statements_root(pool_scope, links, clean_root, bad_gap_root) {
        return Err(Pool5PoiError::BusLinkMismatch);
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk, proved, min_tier)
        .map(|_| ())
        .map_err(Pool5PoiError::SbfVerify)
}

/// Prove `Pool5JoinSplit` (`d = 2`) directly via `MicroVoleithProver` using OS `/dev/urandom` entropy.
pub fn prove_joinsplit_d2_micro_voleith(
    wit: &Pool5JoinSplitWitness,
    profile: MicroVoleithProfile,
) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], MicroVoleithProof), Pool5PoiError> {
    if wit.depth != 2 {
        return Err(Pool5PoiError::UnsupportedDepth(wit.depth));
    }
    let circ = loaded_joinsplit_d2_circuit();
    let (stmt, notes, trace) = wit.build_statement_and_trace()?;
    debug_assert_eq!(trace.len(), pool5_joinsplit_words(2));
    let pub_io = stmt.public_words();
    let proof = MicroVoleithProver::prove_slab_circuit(profile, circ, &pub_io, &trace, JS_MV_CONTEXT)?;
    Ok((stmt, notes, proof))
}

/// Verify a `MicroVoleithProver` `Pool5JoinSplit` (`d = 2`) proof and its bound relayer terms.
pub fn verify_joinsplit_d2_micro_voleith(
    stmt: &Pool5JoinSplitPublic,
    expected_terms: &Pool5JoinSplitRelayerTerms,
    profile: MicroVoleithProfile,
    proof: &MicroVoleithProof,
) -> Result<(), Pool5PoiError> {
    if !stmt.verify_relayer_terms(expected_terms) {
        return Err(Pool5PoiError::RelayerTermsMismatch);
    }
    if stmt.nf0 == stmt.nf1 {
        return Err(Pool5PoiError::Pool5(Pool5Error::DuplicateNullifier));
    }
    let circ = loaded_joinsplit_d2_circuit();
    let pub_io = stmt.public_words();
    MicroVoleithProver::verify_slab_circuit(profile, circ, &pub_io, JS_MV_CONTEXT, proof)?;
    Ok(())
}

/// Atomic gasless `Pool5JoinSplit` + dual zero-wait `Pool5AssociationProof` compliance bundle
/// linked end-to-end via `DRGLINK/BUS/v1` (`poi_link_commit0` and `poi_link_commit1`).
#[derive(Clone, Debug)]
pub struct Pool5JoinSplitWithPoiBundle {
    pub poi_depth: usize,
    pub joinsplit_stmt: Pool5JoinSplitPublic,
    pub joinsplit_proof: MicroVoleithProof,
    pub poi_stmts: [Pool5PoiPublic; 2],
    pub poi_proofs: [MicroVoleithProof; 2],
}

impl Pool5JoinSplitWithPoiBundle {
    /// Prove a `d = 2` `Pool5JoinSplit` together with zero-wait PoI proofs for BOTH input slots
    /// (seamless dummy passthrough keeps 1-note and 2-note spends indistinguishable to venues!).
    pub fn prove(
        js_wit: &Pool5JoinSplitWitness,
        poi_wits: [&Pool5PoiWitness; 2],
        profile: MicroVoleithProfile,
    ) -> Result<(Self, [DrgPool5Note; 2]), Pool5PoiError> {
        let (js_stmt, out_notes, js_proof) = prove_joinsplit_d2_micro_voleith(js_wit, profile)?;
        let (poi0_stmt, poi0_proof) = prove_poi_micro_voleith(poi_wits[0], profile)?;
        let (poi1_stmt, poi1_proof) = prove_poi_micro_voleith(poi_wits[1], profile)?;
        if poi_wits[0].depth != poi_wits[1].depth {
            return Err(Pool5PoiError::UnsupportedDepth(poi_wits[1].depth));
        }
        let bundle = Self {
            poi_depth: poi_wits[0].depth,
            joinsplit_stmt: js_stmt,
            joinsplit_proof: js_proof,
            poi_stmts: [poi0_stmt, poi1_stmt],
            poi_proofs: [poi0_proof, poi1_proof],
        };
        Ok((bundle, out_notes))
    }

    /// Verify the `Pool5JoinSplit` proof, gasless relayer binding, both `DRGLINK/BUS/v1` links,
    /// venue policy (`clean_assoc_root`, `bad_gap_root`, `required_mode`), and both PoI proofs.
    pub fn verify(
        &self,
        expected_terms: &Pool5JoinSplitRelayerTerms,
        expected_clean_root: &[u8; 32],
        expected_bad_gap_root: &[u8; 32],
        required_mode: PoiMode,
        profile: MicroVoleithProfile,
    ) -> Result<(), Pool5PoiError> {
        verify_joinsplit_d2_micro_voleith(
            &self.joinsplit_stmt,
            expected_terms,
            profile,
            &self.joinsplit_proof,
        )?;
        let expected_links = [
            self.joinsplit_stmt.poi_link_commit0,
            self.joinsplit_stmt.poi_link_commit1,
        ];
        for i in 0..2 {
            let ps = &self.poi_stmts[i];
            if ps.pool_scope != self.joinsplit_stmt.pool_scope
                || ps.bus_schema != POOL5_POI_BUS_SCHEMA_V1
                || ps.poi_link_commit != expected_links[i]
                || ps.clean_assoc_root != *expected_clean_root
                || ps.bad_gap_root != *expected_bad_gap_root
                || ps.mode != required_mode
            {
                return Err(Pool5PoiError::BusLinkMismatch);
            }
            verify_poi_micro_voleith(self.poi_depth, ps, profile, &self.poi_proofs[i])?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;
    use dreggference_wire::pool5::{
        pool5_owner_root, pool5_pk_prf, SparsePool5Tree,
    };
    use dreggference_wire::pool5_joinsplit::Pool5JoinSplitInput;

    #[test]
    fn poi_inclusion_exclusion_and_both_under_micro_voleith_and_uniform_plan() {
        let depth = 6usize;
        let scope = [0xAAu8; 32];
        let cm_zero = [0x10u8; 32];
        let cm_clean = [0x20u8; 32];
        let cm_bad = [0x99u8; 32];

        // Build clean association tree (deposits 0 and 7 clean; deposit 5 NOT admitted)
        let mut clean_tree = CleanAssociationTree::new(depth).unwrap();
        let (slot0, _) = (clean_tree.insert_clean(0, cm_zero).unwrap(), ());
        let _ = clean_tree.insert_clean(7, cm_clean).unwrap();

        // Build sorted-gap bad-deposits tree (sanction deposit 5 -> shifted key 6!)
        let mut bad_tree = BadDepositGapTree::new(depth).unwrap();
        bad_tree.sanction_deposit(5).unwrap();
        // Sanctioned deposit 5 must be refused!
        assert_eq!(
            bad_tree.exclusion_proof(5).unwrap_err(),
            Pool5PoiError::DepositSanctioned(5)
        );
        // Clean deposit 0 (shifted key 1 in gap (0, 6)) must succeed!
        let (lo0, hi0, gslot0, gpath0) = bad_tree.exclusion_proof(0).unwrap();
        assert_eq!((lo0, hi0), (0, 6));
        let (aslot0, apath0) = clean_tree.inclusion_proof(0, cm_zero).unwrap();
        assert_eq!(aslot0, slot0);

        let wit_both = Pool5PoiWitness {
            depth,
            pool_scope: scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: clean_tree.root(),
            bad_gap_root: bad_tree.root(),
            mode: PoiMode::Both,
            is_dummy: false,
            note_cm: cm_zero,
            deposit_leaf_idx: 0,
            bus_salt: [0x55u8; 32],
            assoc_leaf_idx: aslot0,
            clean_path: apath0.clone(),
            bad_gap_lo: lo0,
            bad_gap_hi: hi0,
            gap_slot_idx: gslot0,
            gap_path: gpath0.clone(),
        };

        // 1. MicroVoleithProver (`Fast128`): prove & verify Both (Inclusion + Exclusion) at d=6!
        let t0 = Instant::now();
        let (stmt, mv_proof) = prove_poi_micro_voleith(&wit_both, MicroVoleithProfile::Fast128).unwrap();
        let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let t1 = Instant::now();
        verify_poi_micro_voleith(depth, &stmt, MicroVoleithProfile::Fast128, &mv_proof).unwrap();
        let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "[pool5-poi d={depth}] MicroVoleith Fast128 Both: prove={prove_ms:.2}ms verify={verify_ms:.2}ms proof_bytes={}",
            mv_proof.to_bytes().len()
        );

        // Negative tamper: flipping clean_assoc_root or bad_gap_root or mode must fail verification!
        let mut bad_stmt = stmt;
        bad_stmt.clean_assoc_root[0] ^= 0x01;
        assert!(verify_poi_micro_voleith(depth, &bad_stmt, MicroVoleithProfile::Fast128, &mv_proof).is_err());

        let mut bad_stmt2 = stmt;
        bad_stmt2.bad_gap_root[0] ^= 0x01;
        assert!(verify_poi_micro_voleith(depth, &bad_stmt2, MicroVoleithProfile::Fast128, &mv_proof).is_err());

        let mut bad_mode = stmt;
        bad_mode.mode = PoiMode::CleanInclusion;
        assert!(verify_poi_micro_voleith(depth, &bad_mode, MicroVoleithProfile::Fast128, &mv_proof).is_err());

        // 2. Also prove Inclusion-only and Exclusion-only!
        let mut wit_inc = wit_both.clone();
        wit_inc.mode = PoiMode::CleanInclusion;
        let (s_inc, p_inc) = prove_poi_micro_voleith(&wit_inc, MicroVoleithProfile::Fast128).unwrap();
        verify_poi_micro_voleith(depth, &s_inc, MicroVoleithProfile::Fast128, &p_inc).unwrap();

        let mut wit_exc = wit_both.clone();
        wit_exc.mode = PoiMode::BadGapExclusion;
        let (s_exc, p_exc) = prove_poi_micro_voleith(&wit_exc, MicroVoleithProfile::Fast128).unwrap();
        verify_poi_micro_voleith(depth, &s_exc, MicroVoleithProfile::Fast128, &p_exc).unwrap();

        // 3. Sanctioned deposit 5 trying to reuse clean gap (0, 6) must fail!
        let mut bad_dep_wit = wit_exc.clone();
        bad_dep_wit.deposit_leaf_idx = 5;
        bad_dep_wit.note_cm = cm_bad;
        assert!(bad_dep_wit.build_statement_and_trace().is_err());

        // 4. Hiding UniformPlan (`ZKU1`, `Everyday80`) at d=2!
        let mut c2 = CleanAssociationTree::new(2).unwrap();
        let (s2_slot, s2_path) = {
            let slot = c2.insert_clean(3, cm_clean).unwrap();
            (slot, c2.inclusion_proof(3, cm_clean).unwrap().1)
        };
        let mut b2 = BadDepositGapTree::new(2).unwrap();
        b2.sanction_deposit(2).unwrap();
        let (lo2, hi2, gslot2, gpath2) = b2.exclusion_proof(3).unwrap();
        let wit_d2 = Pool5PoiWitness {
            depth: 2,
            pool_scope: scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: c2.root(),
            bad_gap_root: b2.root(),
            mode: PoiMode::Both,
            is_dummy: false,
            note_cm: cm_clean,
            deposit_leaf_idx: 3,
            bus_salt: [0x77u8; 32],
            assoc_leaf_idx: s2_slot,
            clean_path: s2_path,
            bad_gap_lo: lo2,
            bad_gap_hi: hi2,
            gap_slot_idx: gslot2,
            gap_path: gpath2,
        };
        let t2 = Instant::now();
        let (u_stmt, u_proof) = prove_poi_uniform(&wit_d2, BinZkProfile::Everyday80, [0x42; 32]).unwrap();
        let u_prove_ms = t2.elapsed().as_secs_f64() * 1000.0;
        let t3 = Instant::now();
        verify_poi_uniform(2, &u_stmt, BinZkProfile::Everyday80, &u_proof).unwrap();
        let u_verify_ms = t3.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "[pool5-poi d=2] UniformPlan Everyday80 Both: prove={u_prove_ms:.2}ms verify={u_verify_ms:.2}ms"
        );
        let mut u_bad = u_stmt;
        u_bad.poi_link_commit[0] ^= 0x80;
        assert!(verify_poi_uniform(2, &u_bad, BinZkProfile::Everyday80, &u_proof).is_err());

        // 5. Production depth-12 (`16,777,216` leaves!) MicroVoleith timing check!
        let mut c12 = CleanAssociationTree::new(12).unwrap();
        let _ = c12.insert_clean(42, cm_clean).unwrap();
        let (a12_slot, a12_path) = c12.inclusion_proof(42, cm_clean).unwrap();
        let mut b12 = BadDepositGapTree::new(12).unwrap();
        b12.sanction_deposit(41).unwrap();
        b12.sanction_deposit(43).unwrap();
        let (lo12, hi12, g12_slot, g12_path) = b12.exclusion_proof(42).unwrap();
        assert_eq!((lo12, hi12), (42, 44));
        let wit_d12 = Pool5PoiWitness {
            depth: 12,
            pool_scope: scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: c12.root(),
            bad_gap_root: b12.root(),
            mode: PoiMode::Both,
            is_dummy: false,
            note_cm: cm_clean,
            deposit_leaf_idx: 42,
            bus_salt: [0x99u8; 32],
            assoc_leaf_idx: a12_slot,
            clean_path: a12_path,
            bad_gap_lo: lo12,
            bad_gap_hi: hi12,
            gap_slot_idx: g12_slot,
            gap_path: g12_path,
        };
        let t12 = Instant::now();
        let (s12, p12) = prove_poi_micro_voleith(&wit_d12, MicroVoleithProfile::Fast128).unwrap();
        let d12_prove_ms = t12.elapsed().as_secs_f64() * 1000.0;
        let t12v = Instant::now();
        verify_poi_micro_voleith(12, &s12, MicroVoleithProfile::Fast128, &p12).unwrap();
        let d12_verify_ms = t12v.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "[pool5-poi d=12] MicroVoleith Fast128 Both: prove={d12_prove_ms:.2}ms verify={d12_verify_ms:.2}ms proof_bytes={}",
            p12.to_bytes().len()
        );
    }

    #[test]
    fn joinsplit_2x2_linked_to_zero_wait_poi_bundle_end_to_end() {
        let depth = 2usize;
        let sk = [0x51u8; 32];
        let guard = [0x62u8; 32];
        let pk = pool5_pk_prf(&sk);
        let owner = pool5_owner_root(&pk, &guard);
        let asset = [0x07u8; 32];
        let scope = [0xABu8; 32];

        let mut pool = SparsePool5Tree::new(depth).unwrap();
        let n0 = DrgPool5Note::standard(asset, 500, owner, [0x11; 24]);
        let idx0_u32 = pool.insert(n0.commitment()).unwrap().0;
        let idx0 = u64::from(idx0_u32);
        let cm0 = n0.commitment();
        let root = pool.root();

        // Clean association set admits deposit 0; bad-deposits tree sanctions deposit 1!
        let mut clean = CleanAssociationTree::new(depth).unwrap();
        clean.insert_clean(idx0, cm0).unwrap();
        let (aslot0, apath0) = clean.inclusion_proof(idx0, cm0).unwrap();

        let mut bad = BadDepositGapTree::new(depth).unwrap();
        bad.sanction_deposit(1).unwrap();
        let (lo0, hi0, gslot0, gpath0) = bad.exclusion_proof(idx0).unwrap();

        // Spend 1 real note + 1 zero-value dummy note (with fresh OS random nullifier) + gasless relayerFee!
        let inp0 = Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: sk,
            guardian_policy_root: guard,
            note: n0,
            leaf_idx: idx0,
            path: pool.opening(idx0_u32).unwrap().0,
            bus_salt: [0xC1; 32],
        };
        let mut os_rng = XofRng::from_os().unwrap();
        let mut dum_salt = [0u8; 24];
        let mut dum_bus_salt = [0u8; 32];
        os_rng.fill(&mut dum_salt);
        os_rng.fill(&mut dum_bus_salt);
        let inp1 = Pool5JoinSplitInput::dummy_with_salts(
            depth,
            sk,
            guard,
            asset,
            dum_salt,
            dum_bus_salt,
        );
        let dummy_cm = inp1.note.commitment();
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient: [0xD1; 32],
            relayer: [0xE1; 32],
            relayer_fee: 15,
            public_withdraw_amount: 85,
            target_chain_scope: [0xF1; 32],
            memo_hash: [0x99; 32],
        };
        let js_wit = Pool5JoinSplitWitness {
            depth,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset,
            inputs: [inp0.clone(), inp1.clone()],
            out_note0: DrgPool5Note::standard(asset, 300, owner, [0x21; 24]),
            out_note1: DrgPool5Note::standard(asset, 100, owner, [0x22; 24]),
            relayer_terms,
        };

        let poi0 = Pool5PoiWitness {
            depth,
            pool_scope: scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: clean.root(),
            bad_gap_root: bad.root(),
            mode: PoiMode::Both,
            is_dummy: false,
            note_cm: cm0,
            deposit_leaf_idx: idx0,
            bus_salt: inp0.bus_salt,
            assoc_leaf_idx: aslot0,
            clean_path: apath0,
            bad_gap_lo: lo0,
            bad_gap_hi: hi0,
            gap_slot_idx: gslot0,
            gap_path: gpath0,
        };
        let poi1 = Pool5PoiWitness::dummy_for_joinsplit(
            depth,
            scope,
            clean.root(),
            bad.root(),
            PoiMode::Both,
            dummy_cm,
            inp1.leaf_idx,
            inp1.bus_salt,
        );

        let (bundle, _) = Pool5JoinSplitWithPoiBundle::prove(
            &js_wit,
            [&poi0, &poi1],
            MicroVoleithProfile::Fast128,
        )
        .unwrap();

        bundle
            .verify(
                &relayer_terms,
                &clean.root(),
                &bad.root(),
                PoiMode::Both,
                MicroVoleithProfile::Fast128,
            )
            .unwrap();

        // Negative tamper: trying to prove PoI for real slot 0 with `is_dummy = true` produces a
        // DIFFERENT DRGLINK/BUS/v1 commitment -> BusLinkMismatch!
        let spoof_poi0 = Pool5PoiWitness::dummy_for_joinsplit(
            depth,
            scope,
            clean.root(),
            bad.root(),
            PoiMode::Both,
            cm0,
            idx0,
            inp0.bus_salt,
        );
        let (spoof_stmt0, spoof_proof0) =
            prove_poi_micro_voleith(&spoof_poi0, MicroVoleithProfile::Fast128).unwrap();
        let mut spoof_bundle = bundle.clone();
        spoof_bundle.poi_stmts[0] = spoof_stmt0;
        spoof_bundle.poi_proofs[0] = spoof_proof0;
        assert_eq!(
            spoof_bundle
                .verify(
                    &relayer_terms,
                    &clean.root(),
                    &bad.root(),
                    PoiMode::Both,
                    MicroVoleithProfile::Fast128,
                )
                .unwrap_err(),
            Pool5PoiError::BusLinkMismatch
        );

        // Negative tamper: relayer inflates fee -> RelayerTermsMismatch!
        let mut bad_terms = relayer_terms;
        bad_terms.relayer_fee = 20;
        assert_eq!(
            bundle
                .verify(
                    &bad_terms,
                    &clean.root(),
                    &bad.root(),
                    PoiMode::Both,
                    MicroVoleithProfile::Fast128,
                )
                .unwrap_err(),
            Pool5PoiError::RelayerTermsMismatch
        );
    }

    /// The words opcode `121` rebuilds for one link are the circuit's public words.
    #[test]
    fn program_statement_words_are_the_circuit_public_words() {
        let stmt = Pool5PoiPublic {
            pool_scope: [3; 32],
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            poi_link_commit: [4; 32],
            clean_assoc_root: [5; 32],
            bad_gap_root: [6; 32],
            mode: PoiMode::Both,
        };
        let program = dreggference_wire::pool5_association::association_public_words(&[3; 32], &[4; 32], &[5; 32], &[6; 32]);
        assert_eq!(program, stmt.public_words());
    }

    #[test]
    fn association_batch_proves_and_verifies_for_its_links_and_key_only() {
        use dsig_solana_wire::pcs::SolanaSecurityTier;
        let depth = 6;
        let clean = CleanAssociationTree::new(depth).unwrap().root();
        let bad = BadDepositGapTree::new(depth).unwrap().root();
        let scope = [0x5c; 32];
        let wit = |salt: u8| {
            Pool5PoiWitness::dummy_for_joinsplit(depth, scope, clean, bad, PoiMode::Both, [salt; 32], 0, [salt; 32])
        };
        let (w0, w1) = (wit(1), wit(2));
        let links = [w0.build_statement_and_trace().unwrap().0.poi_link_commit,
            w1.build_statement_and_trace().unwrap().0.poi_link_commit];
        let tier = SolanaSecurityTier::Everyday80;
        let proved = prove_pool5_association_sbf([&w0, &w1], tier, &[7; 32]).unwrap();
        let key = pool5_association_sbf_vk(depth).unwrap().1;
        verify_pool5_association_sbf(depth, &key, &scope, &links, &clean, &bad, tier, &proved).unwrap();
        let swapped = [links[1], links[0]];
        assert!(verify_pool5_association_sbf(depth, &key, &scope, &swapped, &clean, &bad, tier, &proved).is_err());
        assert!(verify_pool5_association_sbf(depth, &key, &[0x5d; 32], &links, &clean, &bad, tier, &proved).is_err());
        let other_depth = pool5_association_sbf_vk(2).unwrap().1;
        assert_ne!(other_depth, key);
        assert!(verify_pool5_association_sbf(depth, &other_depth, &scope, &links, &clean, &bad, tier, &proved).is_err());
        assert!(prove_pool5_association_sbf([&w0, &w1], tier, &[0; 32]).is_err());
    }
}

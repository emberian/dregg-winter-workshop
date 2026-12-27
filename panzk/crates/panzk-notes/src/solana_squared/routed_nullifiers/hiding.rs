// SPDX-License-Identifier: AGPL-3.0-or-later
//! The spend of a routed note as one hiding proof (Lean `PanZk.Pool.RoutedNullifiersSlab`).
//!
//! A *routed note* is a `DRGPOOL5` note whose tag names the epoch it was born in ([`routed_tag`]). Its key in the ladder is
//! [`note_key`], of the spend key, the commitment, the note's slot and the scope; nobody but the owner has it. Its value in ladder block
//! `(l, j)` is [`routed_value`]`(key, l, j)`.
//!
//! A [`RoutedSpend`] carries the note tree's root, a horizon `h`, what leaves, two commitments, and for each of its two inputs the
//! `L + 1` values the note routes in epoch `h` and the `L + 1` it routes in epoch `h + 1`. Its proof is of Lean
//! `routedSpendCircuit`: each input's note opens to a commitment with tag `routed_tag(born)` in the note tree, the published values
//! are `routed_value` of that note's key, and [`Shape::slots`] slots hold blocks that tile `[born, h)`, each with an interval opening
//! `lo < value < hi` in the block's tree ([`GapTree`]) whose root is in the table of closed blocks ([`Table`]). A slot that holds
//! no block has the same rows, so neither the key, the birth epoch, the note's slot nor the number of blocks is in what is sent.
//!
//! [`Ladder`] is what a validator holds: the level-0 values of two epochs, a root and a slot counter for the open block of each level,
//! and the table of closed roots. It takes a spend whose proof verifies against its table root at `h` and whose values of the epochs
//! `h ..= now` it does not hold, and records the values of the epoch it is mined in ([`GapInsert`] is the m = 1 case of Lean
//! `SortedGapNft.verifyBatchInsert`). Lean `cover_meets_history`: an earlier spend of the note in `[born, h)` contradicts an opening.
//!
//! [`Trees`] keeps every block's tree and hands out closed blocks whole ([`Bucket`]). A wallet asks for the blocks that closed since
//! it last asked, which is a function of two epochs and of nothing it owns, and makes its own openings
//! ([`ObliviousHorizonSync`]); notes reach it as records under its diversified ML-KEM-1024 address ([`pay_routed`]).
//!
//! The words a prover chooses are laid out by Lean `adviceWords`; the rest of the witness is computed by the order Lean emits beside
//! the circuit ([`Circuit::witness`]).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use dreggference_wire::pool_spend::{QuadStep, quad_node_hash};
use dreggference_wire::pool5::{DrgPool5Note, pool5_owner_root, pool5_pk_prf};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::{shake256_parts, turboshake256};
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem_diversified::{Address, CT_BYTES, Wallet, encapsulate};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use zeroize::Zeroizing;

use super::{Block, closing, cover};

pub type Hash = [u8; 32];

const ZERO: Hash = [0; 32];
/// The largest value: every tree begins as the one gap `(0, MAX)`.
const MAX: Hash = [0xFF; 32];

// --- The ladder's shape and the circuit ---

/// Lean `RoutedNullifiersSlab.Params`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// The top level `L`: a spend publishes `L + 1` values an epoch.
    pub levels: u32,
    /// Slots of an input's cover: a note is spent while a tiling of `[born, h)` has at most this many blocks.
    pub slots: usize,
    /// Runs, and so epochs, are below `2^run_bits`.
    pub run_bits: u32,
    /// The 4-ary note tree's depth.
    pub note_depth: usize,
    /// The depth of a block's binary tree of gaps.
    pub gap_depth: usize,
    /// The depth of the 4-ary table of closed roots.
    pub table_depth: usize,
}

impl Shape {
    /// The circuit the tests prove.
    pub const TEST: Shape = Shape { levels: 2, slots: 4, run_bits: 6, note_depth: 2, gap_depth: 4, table_depth: 4 };
    /// Runs of up to `2^8` epochs, notes up to `2^8` epochs old, `2^20` epochs, `4^12` notes, `2^16` values a block.
    pub const L8: Shape = Shape { levels: 8, slots: 16, run_bits: 20, note_depth: 12, gap_depth: 16, table_depth: 12 };

    fn l1(&self) -> usize {
        self.levels as usize + 1
    }

    /// Public words of a spend (Lean `pubWords`).
    pub fn public_words(&self) -> usize {
        30 + 16 * self.l1()
    }

    /// Words of a slot that the prover chooses (Lean `slotAdvice`).
    fn slot_advice(&self) -> usize {
        self.l1() + 14 + 5 * self.gap_depth + 20 * self.table_depth
    }

    /// Words of the whole witness that the prover chooses (Lean `adviceWords`).
    pub fn advice_words(&self) -> usize {
        4 + 2 * (19 + 20 * self.note_depth + self.slots * self.slot_advice()) + 24
    }

    /// Lean `Params.WF`, and a table that has a place for every block.
    fn ok(&self) -> bool {
        self.run_bits + self.levels < 64
            && 2 * self.note_depth < 64
            && self.gap_depth < 64
            && 2 * self.table_depth < 64
            && (u128::from(self.levels) + 1) << self.run_bits <= 1u128 << (2 * self.table_depth)
    }

    /// A block's place in the table of closed roots: `level * 2^R + run`.
    pub fn place(&self, b: &Block) -> u64 {
        (u64::from(b.level) << self.run_bits) + b.run
    }
}

/// Lean `routedSpendCircuit` of a shape, and the order its witness is computed in.
pub struct Circuit {
    pub shape: Shape,
    slab: LoadedSlabCircuit,
    run: &'static [u8],
}

impl Circuit {
    /// The circuit of `slbc` (Lean `routedSpendSlbc`) with its run order `run` (Lean `routedSpendRun`).
    pub fn load(shape: Shape, slbc: &[u8], run: &'static [u8]) -> Result<Self, String> {
        let slab = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(|e| format!("the routed spend circuit: {e:?}"))?;
        if !shape.ok() || slab.pub_io_len() != shape.public_words() {
            return Err("a routed spend circuit of another shape".into());
        }
        Ok(Circuit { shape, slab, run })
    }

    /// [`Shape::TEST`].
    pub fn test() -> &'static Circuit {
        static C: OnceLock<Circuit> = OnceLock::new();
        C.get_or_init(|| {
            let slbc = include_bytes!("../../../../panzk-zkvm/artifacts/routed_nullifiers/routed_spend_test.slbc");
            let run = include_bytes!("../../../../panzk-zkvm/artifacts/routed_nullifiers/routed_spend_test.slrn");
            Circuit::load(Shape::TEST, slbc, run).expect("the emitted test circuit")
        })
    }

    /// [`Shape::L8`].
    pub fn l8() -> &'static Circuit {
        static C: OnceLock<Circuit> = OnceLock::new();
        C.get_or_init(|| {
            let slbc = include_bytes!("../../../../panzk-zkvm/artifacts/routed_nullifiers/routed_spend_l8.slbc");
            let run = include_bytes!("../../../../panzk-zkvm/artifacts/routed_nullifiers/routed_spend_l8.slrn");
            Circuit::load(Shape::L8, slbc, run).expect("the emitted circuit")
        })
    }

    #[cfg(any(test, feature = "deterministic-testing"))]
    pub fn counts(&self) -> (usize, usize, usize, usize, usize) {
        self.slab.mosaic_cost_counts()
    }

    /// The digest a key that names this circuit holds.
    pub fn digest(&self) -> &[u8; 50] {
        self.slab.digest50()
    }

    /// The witness of the public words and the prover's words, by the emitted order.
    fn witness(&self, public: &[u64], advice: &[u64]) -> Result<Zeroizing<Vec<u64>>, String> {
        if public.len() != self.shape.public_words() || advice.len() != self.shape.advice_words() {
            return Err("a witness of another shape".into());
        }
        let values = Zeroizing::new([public, advice].concat());
        self.slab.run(self.run, &values).map(Zeroizing::new).map_err(|e| format!("the routed spend's witness: {e:?}"))
    }
}

// --- Hashes (Lean §1) ---

fn hash32(tag: &[u8], parts: &[&[u8]]) -> Hash {
    let mut msg = tag.to_vec();
    parts.iter().for_each(|p| msg.extend_from_slice(p));
    let mut out = [0u8; 32];
    turboshake256(&msg, 0x1F, &mut out);
    out
}

fn words(h: &Hash) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The tag of a routed note born in epoch `born` (Lean `routedAppTag`): the epoch, `"DRGRNB/1"`, and zeros.
pub fn routed_tag(born: u64) -> Hash {
    let mut t = [0u8; 32];
    t[..8].copy_from_slice(&born.to_le_bytes());
    t[8..16].copy_from_slice(b"DRGRNB/1");
    t
}

/// A routed note.
pub fn routed_note(asset: Hash, amount: u64, owner: Hash, born: u64, salt: [u8; 24]) -> DrgPool5Note {
    DrgPool5Note { asset_id: asset, amount, owner_root: owner, app_tag: routed_tag(born), salt }
}

/// The birth epoch a note's tag names, when it is a routed note's.
pub fn born_of(note: &DrgPool5Note) -> Option<u64> {
    let born = u64::from_le_bytes(note.app_tag[..8].try_into().expect("8 bytes"));
    (note.app_tag == routed_tag(born)).then_some(born)
}

/// The key of the note with commitment `cm` at slot `at` of the note tree, under the spend key `sk` (Lean `noteKey`).
pub fn note_key(sk: &Hash, cm: &Hash, at: u64, scope: &Hash) -> Hash {
    hash32(b"DRGRKEY/1", &[sk, cm, &at.to_le_bytes(), scope])
}

/// The value of the note of key `key` in block `(level, run)` (Lean `routedNf`).
pub fn routed_value(key: &Hash, level: u32, run: u64) -> Hash {
    hash32(b"DRGRNF/2", &[key, &u64::from(level).to_le_bytes(), &run.to_le_bytes()])
}

fn gap_leaf(lo: &Hash, hi: &Hash) -> Hash {
    hash32(b"DRGRGAP/1", &[lo, hi])
}

fn gap_node(l: &Hash, r: &Hash) -> Hash {
    hash32(b"DRGRGN/1", &[l, r])
}

/// A value's bytes from the most significant: their order is the values' (Lean `val4`: four little-endian words).
fn be(x: &Hash) -> Hash {
    let mut b = *x;
    b.reverse();
    b
}

/// `a < b` as numbers.
pub fn less(a: &Hash, b: &Hash) -> bool {
    be(a) < be(b)
}

/// The root above `leaf` at slot `at`, by its siblings from the leaf up (Lean `merkleEvalPath`).
fn path_root(leaf: Hash, at: u64, path: &[Hash]) -> Hash {
    path.iter().enumerate().fold(leaf, |cur, (l, sib)| if at >> l & 1 == 1 { gap_node(sib, &cur) } else { gap_node(&cur, sib) })
}

// --- A block's tree of gaps ---

/// An interval opening: the gap `(lo, hi)` at `slot`, and its siblings from the leaf up (Lean `Opening`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opened {
    pub slot: u64,
    pub lo: Hash,
    pub hi: Hash,
    pub path: Vec<Hash>,
}

impl Opened {
    /// The root the opening is under.
    pub fn root(&self) -> Hash {
        path_root(gap_leaf(&self.lo, &self.hi), self.slot, &self.path)
    }

    /// Lean `Opening.check`.
    pub fn check(&self, depth: usize, root: &Hash, x: &Hash) -> bool {
        self.slot < 1 << depth && self.path.len() == depth && less(&self.lo, x) && less(x, &self.hi) && self.root() == *root
    }
}

/// What shows one value entering a tree: the gap it splits, with its path, and the path of the first free slot after the split
/// (Lean `SortedGapNft.RunProof` of one value).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GapInsert {
    pub slot: u64,
    pub lo: Hash,
    pub hi: Hash,
    pub path: Vec<Hash>,
    pub tail: Vec<Hash>,
}

/// From `(root, next)`, the tree after `x` enters by `w`: the gap `(lo, hi)` at `w.slot` becomes `(lo, x)`, and the free slot
/// `next` becomes `(x, hi)`.
pub fn verify_gap_insert(depth: usize, root: &Hash, next: u64, x: &Hash, w: &GapInsert) -> Option<(Hash, u64)> {
    let fits = w.path.len() == depth && w.tail.len() == depth && w.slot < next && next < 1 << depth;
    if !fits || !less(&w.lo, x) || !less(x, &w.hi) || path_root(gap_leaf(&w.lo, &w.hi), w.slot, &w.path) != *root {
        return None;
    }
    let split = path_root(gap_leaf(&w.lo, x), w.slot, &w.path);
    if path_root(gap_leaf(&ZERO, &ZERO), next, &w.tail) != split {
        return None;
    }
    Some((path_root(gap_leaf(x, &w.hi), next, &w.tail), next + 1))
}

/// The values of one block as gaps between them, in the order they came (Lean `MTree` with `HonestTree`): slot 0 begins as
/// `(0, MAX)`, a slot never written is the gap `(0, 0)`.
#[derive(Clone, Debug)]
pub struct GapTree {
    depth: usize,
    leaves: Vec<(Hash, Hash)>,
    /// `rows[l][i]`: node `i` at height `l`, as far as a leaf below it was written.
    rows: Vec<Vec<Hash>>,
    empty: Vec<Hash>,
    /// The slot of the gap that begins at a value, by the value's bytes from the most significant.
    by_lo: BTreeMap<Hash, u64>,
}

impl GapTree {
    fn bare(depth: usize) -> Self {
        let mut empty = vec![gap_leaf(&ZERO, &ZERO)];
        for l in 0..depth {
            empty.push(gap_node(&empty[l], &empty[l]));
        }
        GapTree { depth, leaves: Vec::new(), rows: vec![Vec::new(); depth + 1], empty, by_lo: BTreeMap::new() }
    }

    /// The tree of no values.
    pub fn new(depth: usize) -> Self {
        let mut t = Self::bare(depth);
        t.put(0, (ZERO, MAX));
        t
    }

    /// The tree of these leaves, in slot order. `None` when they are more than its slots.
    pub fn of(depth: usize, leaves: &[(Hash, Hash)]) -> Option<Self> {
        if leaves.is_empty() || leaves.len() as u64 > 1 << depth {
            return None;
        }
        let mut t = Self::bare(depth);
        t.leaves = leaves.to_vec();
        t.rows[0] = leaves.iter().enumerate().map(|(i, (lo, hi))| {
            t.by_lo.insert(be(lo), i as u64);
            gap_leaf(lo, hi)
        }).collect();
        for l in 0..depth {
            t.rows[l + 1] = t.rows[l].chunks(2)
                .map(|pair| gap_node(&pair[0], pair.get(1).unwrap_or(&t.empty[l])))
                .collect();
        }
        Some(t)
    }

    fn node(&self, l: usize, i: u64) -> Hash {
        self.rows[l].get(i as usize).copied().unwrap_or(self.empty[l])
    }

    /// Write slot `slot`, which is a written slot or the first free one.
    fn put(&mut self, slot: u64, leaf: (Hash, Hash)) {
        if slot as usize == self.leaves.len() {
            self.leaves.push(leaf);
        } else {
            self.leaves[slot as usize] = leaf;
        }
        self.by_lo.insert(be(&leaf.0), slot);
        let (mut cur, mut i) = (gap_leaf(&leaf.0, &leaf.1), slot);
        for l in 0..=self.depth {
            let e = self.empty[l];
            let row = &mut self.rows[l];
            if row.len() <= i as usize {
                row.resize(i as usize + 1, e);
            }
            row[i as usize] = cur;
            if l < self.depth {
                cur = gap_node(&self.node(l, i & !1), &self.node(l, i | 1));
                i >>= 1;
            }
        }
    }

    pub fn root(&self) -> Hash {
        self.node(self.depth, 0)
    }

    /// The gaps, in slot order.
    pub fn leaves(&self) -> &[(Hash, Hash)] {
        &self.leaves
    }

    fn path(&self, slot: u64) -> Vec<Hash> {
        (0..self.depth).map(|l| self.node(l, slot >> l ^ 1)).collect()
    }

    /// The opening that shows `x` is not a value of the tree; `None` when it is one (or is `0` or `MAX`).
    pub fn open(&self, x: &Hash) -> Option<Opened> {
        let (_, &slot) = self.by_lo.range(..=be(x)).next_back()?;
        let (lo, hi) = self.leaves[slot as usize];
        (less(&lo, x) && less(x, &hi)).then(|| Opened { slot, lo, hi, path: self.path(slot) })
    }

    /// Put `x` among the values. `None`, and nothing changes, when it is one already or the tree is full.
    pub fn insert(&mut self, x: &Hash) -> Option<GapInsert> {
        let o = self.open(x)?;
        let next = self.leaves.len() as u64;
        if next >= 1 << self.depth {
            return None;
        }
        self.put(o.slot, (o.lo, *x));
        let tail = self.path(next);
        self.put(next, (*x, o.hi));
        Some(GapInsert { slot: o.slot, lo: o.lo, hi: o.hi, path: o.path, tail })
    }
}

// --- The table of closed roots ---

/// A 4-ary tree of 32-byte leaves by place, empty places zero: the pool's node hash, so its root is Lean `pool5Root`.
#[derive(Clone, Debug)]
pub struct Table {
    depth: usize,
    nodes: BTreeMap<(usize, u64), Hash>,
    zero: Vec<Hash>,
}

impl Table {
    pub fn new(depth: usize) -> Self {
        let mut zero = vec![ZERO];
        for l in 0..depth {
            zero.push(quad_node_hash(&[zero[l]; 4]));
        }
        Table { depth, nodes: BTreeMap::new(), zero }
    }

    fn node(&self, l: usize, i: u64) -> Hash {
        self.nodes.get(&(l, i)).copied().unwrap_or(self.zero[l])
    }

    pub fn root(&self) -> Hash {
        self.node(self.depth, 0)
    }

    /// The leaf at `at`: zero when nothing was put there.
    pub fn get(&self, at: u64) -> Hash {
        self.node(0, at)
    }

    pub fn set(&mut self, at: u64, leaf: Hash) {
        self.nodes.insert((0, at), leaf);
        let mut i = at;
        for l in 0..self.depth {
            let group = i >> 2;
            let kids = std::array::from_fn(|k| self.node(l, 4 * group + k as u64));
            self.nodes.insert((l + 1, group), quad_node_hash(&kids));
            i = group;
        }
    }

    /// The places written and their leaves, in order of place.
    pub fn leaves(&self) -> Vec<(u64, Hash)> {
        self.nodes.range((0, 0)..(1, 0)).map(|(k, v)| (k.1, *v)).collect()
    }

    /// The table of these leaves.
    pub fn of(depth: usize, leaves: &[(u64, Hash)]) -> Self {
        let mut t = Table::new(depth);
        leaves.iter().for_each(|(at, leaf)| t.set(*at, *leaf));
        t
    }

    /// The path of place `at`, from the leaf up.
    pub fn path(&self, at: u64) -> Vec<QuadStep> {
        let mut i = at;
        (0..self.depth)
            .map(|l| {
                let (group, position) = (i >> 2, (i & 3) as u8);
                let mut others = (0..4u64).filter(|k| *k != u64::from(position)).map(|k| self.node(l, 4 * group + k));
                i = group;
                QuadStep { position, siblings: std::array::from_fn(|_| others.next().expect("three siblings")) }
            })
            .collect()
    }
}

// --- A spend, as it is sent ---

/// The public words of a spend, in the circuit's order (Lean `mkRoutedPubIo`): the note tree's root, the scope and the table
/// root; the horizon; the asset and amount that leave; the two commitments and the binding; each input's values.
fn statement(roots: &[&Hash; 3], horizon: u64, asset: &Hash, out: u64, made_and_binding: &[&Hash; 3], values: &[Values; 2]) -> Vec<u64> {
    let mut w = Vec::new();
    roots.iter().for_each(|h| w.extend(words(h)));
    w.push(horizon);
    w.extend(words(asset));
    w.push(out);
    made_and_binding.iter().for_each(|h| w.extend(words(h)));
    for v in values {
        v.now.iter().chain(&v.next).for_each(|h| w.extend(words(h)));
    }
    w
}

/// What one input publishes: its note's values of levels `0..=L` in the epoch of the horizon, and in the next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Values {
    pub now: Vec<Hash>,
    pub next: Vec<Hash>,
}

/// A spend of routed notes as a receiver sees it. Which notes, when they were born and where they are, it does not learn.
#[derive(Clone, Debug)]
pub struct RoutedSpend {
    /// A root of the note tree. Whether it is one, the receiver knows.
    pub anchor: Hash,
    pub horizon: u64,
    /// The asset that leaves, zero when nothing does, and how much.
    pub asset: Hash,
    pub out: u64,
    /// The notes it makes.
    pub made: [Hash; 2],
    pub values: [Values; 2],
    pub proof: SlabCircuitProof,
}

impl RoutedSpend {
    /// The statement (Lean `mkRoutedPubIo`), for the table root a validator has at the horizon.
    fn words(&self, scope: &Hash, table_root: &Hash, binding: &Hash) -> Vec<u64> {
        statement(&[&self.anchor, scope, table_root], self.horizon, &self.asset, self.out, &[&self.made[0], &self.made[1], binding], &self.values)
    }

    /// The values the spend routes when it is mined in epoch `now`, per input: `None` outside `horizon ..= horizon + 1`.
    fn mined(&self, now: u64) -> Option<[&[Hash]; 2]> {
        let next = match now.checked_sub(self.horizon)? {
            0 => false,
            1 => true,
            _ => return None,
        };
        Some([0, 1].map(|i| if next { &self.values[i].next[..] } else { &self.values[i].now[..] }))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.anchor.to_vec();
        b.extend(self.horizon.to_le_bytes());
        b.extend(self.asset);
        b.extend(self.out.to_le_bytes());
        b.extend(self.made.as_flattened());
        for v in &self.values {
            b.extend(v.now.as_flattened());
            b.extend(v.next.as_flattened());
        }
        b.extend(self.proof.to_bytes());
        b
    }

    pub fn from_bytes(shape: &Shape, b: &[u8]) -> Option<Self> {
        let head = 144 + 4 * 32 * shape.l1();
        let (h, proof) = b.split_at_checked(head)?;
        let at = |i: usize| -> Hash { h[i..i + 32].try_into().expect("32 bytes") };
        let n = |i: usize| u64::from_le_bytes(h[i..i + 8].try_into().expect("8 bytes"));
        let list = |i: usize| -> Vec<Hash> { (0..shape.l1()).map(|k| at(i + 32 * k)).collect() };
        let values = std::array::from_fn(|i| {
            let base = 144 + 2 * 32 * shape.l1() * i;
            Values { now: list(base), next: list(base + 32 * shape.l1()) }
        });
        Some(RoutedSpend { anchor: at(0), horizon: n(32), asset: at(40), out: n(72), made: [at(80), at(112)], values, proof: SlabCircuitProof::from_wire_bytes(proof).ok()? })
    }
}

// --- What a validator holds ---

/// Why a spend was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    /// A horizon other than this epoch or the one before, or a spend of another shape.
    Horizon,
    /// The spend's note root is not one of the note tree's.
    Anchor,
    /// The proof does not verify for this statement.
    Proof(String),
    /// A value of that epoch is held: the note was spent.
    Spent(u64),
    /// The two inputs are one note.
    Twice,
    /// The witness of that level does not insert the value.
    Insert(u32),
}

/// What a validator of routed notes holds (Lean `Step.VState`, the closed roots as a [`Table`]): the level-0 values of the epochs
/// `cur - 1` and `cur`, the root and next free slot of the open block of each level, and the table of closed roots with its root
/// as it was an epoch ago.
#[derive(Clone, Debug)]
pub struct Ladder {
    shape: Shape,
    /// What its notes' keys are scoped to: one ladder, one scope.
    scope: Hash,
    cur: u64,
    prev: BTreeSet<Hash>,
    current: BTreeSet<Hash>,
    open: Vec<(Hash, u64)>,
    closed: Table,
    closed_before: Hash,
    genesis: Hash,
}

impl Ladder {
    /// A validator of the notes of `scope`, whose first epoch is `epoch`.
    pub fn starting(shape: Shape, scope: Hash, epoch: u64) -> Self {
        assert!(shape.ok() && epoch < 1 << shape.run_bits, "a ladder its circuit proves");
        let genesis = GapTree::new(shape.gap_depth).root();
        let closed = Table::new(shape.table_depth);
        let closed_before = closed.root();
        Ladder { shape, scope, cur: epoch, prev: BTreeSet::new(), current: BTreeSet::new(), open: vec![(genesis, 1); shape.l1()], closed, closed_before, genesis }
    }

    pub fn epoch(&self) -> u64 {
        self.cur
    }

    /// The mutable verifier state, under an account key that pins the shape. The scope
    /// comes from the ledger and address. Archive data is checked against these roots.
    pub fn commitment(&self) -> Hash {
        let mut data = self.cur.to_le_bytes().to_vec();
        data.extend(self.closed_before);
        data.extend(self.closed.root());
        for (root, next) in &self.open {
            data.extend(root);
            data.extend(next.to_le_bytes());
        }
        for values in [&self.prev, &self.current] {
            data.extend((values.len() as u64).to_le_bytes());
            for value in values {
                data.extend(value);
            }
        }
        hash32(b"solana-squared.hiding-ladder/v1", &[&data])
    }

    /// The root of the table of closed blocks as a spend at horizon `h` names it: of the blocks closed by `h`.
    pub fn table_root(&self, h: u64) -> Option<Hash> {
        match self.cur.checked_sub(h) {
            Some(0) => Some(self.closed.root()),
            Some(1) => Some(self.closed_before),
            _ => None,
        }
    }

    /// Values and roots held: `(active values, closed roots, open blocks)`.
    pub fn footprint(&self) -> (usize, usize, usize) {
        (self.prev.len() + self.current.len(), self.closed.leaves().len(), self.open.len())
    }

    /// The table of closed roots: public, a root a closed block.
    pub fn table(&self) -> &Table {
        &self.closed
    }

    /// The epochs from the horizon to this one are the validator's to check: it holds their level-0 values, and neither input's is
    /// among them. This is of the state now, so it is asked again when a spend is recorded ([`Self::commit`]).
    fn unspent(&self, spend: &RoutedSpend) -> Result<(), Refused> {
        let l1 = self.shape.l1();
        if self.table_root(spend.horizon).is_none() || spend.values.iter().any(|v| v.now.len() != l1 || v.next.len() != l1) {
            return Err(Refused::Horizon);
        }
        for v in &spend.values {
            let (first, second) = if spend.horizon == self.cur { (&self.current, None) } else { (&self.prev, Some(&self.current)) };
            if first.contains(&be(&v.now[0])) {
                return Err(Refused::Spent(spend.horizon));
            }
            if second.is_some_and(|s| s.contains(&be(&v.next[0]))) {
                return Err(Refused::Spent(self.cur));
            }
        }
        if spend.values[0].now[0] == spend.values[1].now[0] {
            return Err(Refused::Twice);
        }
        Ok(())
    }

    /// Whether the spend is taken now: its note root is one of `anchors` (the note tree's, which the caller keeps), neither
    /// note's value of the epochs since its horizon is held, and its proof verifies for this ladder's scope and table root.
    pub fn accept(&self, circuit: &Circuit, spend: &RoutedSpend, anchors: &[Hash], binding: &Hash, profile: BinZkProfile) -> Result<(), Refused> {
        if circuit.shape != self.shape {
            return Err(Refused::Horizon);
        }
        if !anchors.contains(&spend.anchor) {
            return Err(Refused::Anchor);
        }
        self.unspent(spend)?;
        let table_root = self.table_root(spend.horizon).ok_or(Refused::Horizon)?;
        let w = spend.words(&self.scope, &table_root, binding);
        verify_slab_circuit(&circuit.slab, &w, binding, profile, Destination::Offchain, &spend.proof).map_err(|e| Refused::Proof(format!("{e:?}")))
    }

    /// Record an accepted spend mined now: every level's open block takes each input's value of this epoch by its witness
    /// (`inserts[i][l]` for input `i`, level `l`), and the current set its level-0 value. The values held are asked again:
    /// a spend accepted in one epoch and recorded in the next meets what was recorded between (Lean `stepInsert` is one step).
    pub fn commit(&mut self, spend: &RoutedSpend, inserts: &[Vec<GapInsert>; 2]) -> Result<(), Refused> {
        self.unspent(spend)?;
        let vals = spend.mined(self.cur).ok_or(Refused::Horizon)?;
        let mut open = self.open.clone();
        for (vals, ws) in vals.iter().zip(inserts) {
            if vals.len() != open.len() || ws.len() != open.len() {
                return Err(Refused::Insert(0));
            }
            for (l, (x, w)) in vals.iter().zip(ws).enumerate() {
                let (root, next) = open[l];
                open[l] = verify_gap_insert(self.shape.gap_depth, &root, next, x, w).ok_or(Refused::Insert(l as u32))?;
            }
        }
        // unspent checked both against the current set. At a previous horizon their
        // mined values are the next epoch's, so also check the pair against each other.
        let keys = vals.map(|v| be(&v[0]));
        if keys[0] == keys[1] {
            return Err(Refused::Spent(self.cur));
        }
        self.current.extend(keys);
        self.open = open;
        Ok(())
    }

    /// End the current epoch (Lean `stepAdvance`): the open blocks whose last epoch it was go into the table, the current set
    /// becomes the previous one.
    pub fn end_epoch(&mut self) {
        let c = self.cur;
        assert!(c + 1 < 1 << self.shape.run_bits, "the ladder's last epoch");
        self.closed_before = self.closed.root();
        for l in 0..=self.shape.levels {
            if (c + 1) % (1u64 << l) == 0 {
                let b = Block { level: l, run: c >> l };
                self.closed.set(self.shape.place(&b), self.open[l as usize].0);
                self.open[l as usize] = (self.genesis, 1);
            }
        }
        self.prev = core::mem::take(&mut self.current);
        self.cur = c + 1;
    }
}

// --- Whoever keeps the trees ---

/// A closed block, whole: its gaps in slot order. Anybody may have it; it says nothing of who asks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bucket {
    pub block: Block,
    pub leaves: Vec<(Hash, Hash)>,
}

impl Bucket {
    pub fn bytes(&self) -> usize {
        12 + 64 * self.leaves.len()
    }
}

/// Every block's tree (a block producer, or a service wallets ask): it writes the insertion witnesses of the open blocks and
/// hands out closed blocks.
#[derive(Clone, Debug)]
pub struct Trees {
    shape: Shape,
    cur: u64,
    // An account snapshot shares closed blocks. Only an open block can be written.
    trees: BTreeMap<Block, Arc<GapTree>>,
}

impl Trees {
    pub fn starting(shape: Shape, epoch: u64) -> Self {
        Trees { shape, cur: epoch, trees: BTreeMap::new() }
    }

    fn tree(&mut self, b: Block) -> &mut GapTree {
        let depth = self.shape.gap_depth;
        Arc::make_mut(self.trees.entry(b).or_insert_with(|| Arc::new(GapTree::new(depth))))
    }

    /// Put the values a spend mined now routes into the open blocks; the witnesses of each input's levels. `None`, and nothing
    /// changes, when a block holds one of them already or is full.
    pub fn insert(&mut self, spend: &RoutedSpend) -> Option<[Vec<GapInsert>; 2]> {
        let (c, cap) = (self.cur, 1usize << self.shape.gap_depth);
        let vals = spend.mined(c)?;
        if vals.iter().any(|v| v.len() != self.shape.l1()) {
            return None;
        }
        for l in 0..self.shape.l1() {
            let (a, b) = (vals[0].get(l)?, vals[1].get(l)?);
            let t = self.tree(Block { level: l as u32, run: c >> l });
            if a == b || t.open(a).is_none() || t.open(b).is_none() || t.leaves().len() + 2 > cap {
                return None;
            }
        }
        let mut put = |i: usize| -> Vec<GapInsert> {
            (0..vals[i].len()).map(|l| self.tree(Block { level: l as u32, run: c >> l }).insert(&vals[i][l]).expect("a value its block lacks, and room")).collect()
        };
        Some([put(0), put(1)])
    }

    pub fn end_epoch(&mut self) {
        self.cur += 1;
    }

    /// A closed block of the ladder, whole. `None` for a block that is not closed.
    pub fn bucket(&self, b: &Block) -> Option<Bucket> {
        let closed = b.level <= self.shape.levels && b.stop() <= self.cur;
        closed.then(|| Bucket { block: *b, leaves: self.trees.get(b).map_or_else(|| vec![(ZERO, MAX)], |t| t.leaves().to_vec()) })
    }
}

// --- A spend, before it is proved ---

/// A routed note as its owner holds it: the note, what spends it, and where it is in the note tree.
#[derive(Clone, Copy, Debug)]
pub struct Held {
    pub note: DrgPool5Note,
    pub sk: Hash,
    /// The root of the owner's guardian policy.
    pub guard: Hash,
    pub at: u64,
}

impl Held {
    /// The birth epoch the note's tag names.
    pub fn born(&self) -> Option<u64> {
        born_of(&self.note)
    }

    /// The note's key in the ladder.
    pub fn key(&self, scope: &Hash) -> Hash {
        note_key(&self.sk, &self.note.commitment(), self.at, scope)
    }
}

/// One block of an input's cover: its interval opening, and the path of the block's place in the table of closed roots.
#[derive(Clone, Debug)]
pub struct Slot {
    pub block: Block,
    pub opened: Opened,
    pub table: Vec<QuadStep>,
}

/// One real input: the note, its path in the note tree, and blocks that tile `[born, horizon)`, left to right.
#[derive(Clone, Debug)]
pub struct Input {
    pub held: Held,
    pub path: Vec<QuadStep>,
    pub cover: Vec<Slot>,
}

/// All that a proof of a spend is made from. An input that is `None` is a dummy: a note of nothing, in no tree.
#[derive(Clone, Debug)]
pub struct Spending {
    pub scope: Hash,
    pub binding: Hash,
    /// The note tree's root, and the root of the table of closed blocks at the horizon.
    pub anchor: Hash,
    pub table_root: Hash,
    pub horizon: u64,
    pub inputs: [Option<Input>; 2],
    /// The asset of every note in it.
    pub asset: Hash,
    pub made: [DrgPool5Note; 2],
    /// What leaves, of that asset.
    pub out: u64,
}

/// The words a prover chooses, in the order of Lean `adviceWords`.
struct Advice(Zeroizing<Vec<u64>>);

impl Advice {
    fn word(&mut self, w: u64) {
        self.0.push(w);
    }

    fn mask(&mut self, on: bool) {
        self.0.push(if on { u64::MAX } else { 0 });
    }

    fn hash(&mut self, h: &Hash) {
        self.0.extend(words(h));
    }

    /// One level of a 4-ary path (Lean `quadMerkleStepSlotW`): the four masks, then the four children with `cur` in its place.
    /// Returns the node above.
    fn quad(&mut self, step: &QuadStep, cur: &Hash) -> Hash {
        (0..4u8).for_each(|p| self.mask(p == step.position & 3));
        let kids = step.children(cur);
        kids.iter().for_each(|k| self.hash(k));
        quad_node_hash(&kids)
    }

    /// One slot of the cover (Lean `slotAdvice`): a block with its opening and its place in the table, or nothing.
    fn slot(&mut self, s: &Shape, slot: Option<&Slot>) -> Result<(), String> {
        let empty = QuadStep { position: 0, siblings: [ZERO; 3] };
        // A slot that holds nothing opens the gap `(0, MAX)` of a tree of its own, around the note's value in block `(0, 0)`.
        let nothing = (Block { level: 0, run: 0 }, Opened { slot: 0, lo: ZERO, hi: MAX, path: vec![ZERO; s.gap_depth] }, vec![empty; s.table_depth]);
        let (b, o, table) = slot.map_or((&nothing.0, &nothing.1, &nothing.2), |x| (&x.block, &x.opened, &x.table));
        if b.level > s.levels || b.run >> s.run_bits != 0 || o.path.len() != s.gap_depth || table.len() != s.table_depth {
            return Err(format!("block {b:?} is not of this ladder"));
        }
        self.mask(slot.is_some());
        (0..=s.levels).for_each(|l| self.mask(l == b.level));
        [u64::from(b.level), b.run, b.run << b.level, (b.run + 1) << b.level].into_iter().for_each(|w| self.word(w));
        self.hash(&o.lo);
        self.hash(&o.hi);
        self.word(o.slot);
        for (t, sib) in o.path.iter().enumerate() {
            self.mask(o.slot >> t & 1 == 1);
            self.hash(sib);
        }
        table.iter().fold(o.root(), |cur, step| self.quad(step, &cur));
        Ok(())
    }
}

impl Spending {
    /// The notes of nothing that stand in for the inputs it lacks, from the proof's seed: a key, a guard and a note each.
    fn dummies(&self, rng: &mut XofRng) -> [Held; 2] {
        std::array::from_fn(|_| {
            let mut fresh = || -> Hash {
                let mut b = [0u8; 32];
                rng.fill(&mut b);
                b
            };
            let (sk, guard, salt) = (fresh(), fresh(), fresh());
            let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
            // Born at the horizon: its cover is empty. Bit 63 of its slot is set, which no slot of a tree has.
            Held { note: routed_note(self.asset, 0, owner, self.horizon, salt[..24].try_into().expect("24 bytes")), sk, guard, at: 1 << 63 }
        })
    }

    /// Prove it.
    pub fn prove(&self, circuit: &Circuit, profile: BinZkProfile, seed: [u8; 32]) -> Result<RoutedSpend, String> {
        let (s, h) = (&circuit.shape, self.horizon);
        let made = self.made.map(|n| n.commitment());
        let secret: Vec<u64> = self.inputs.iter().flatten().flat_map(|i| words(&i.held.sk)).collect();
        let mut rng = XofRng::bound(seed, b"solana-squared/routed-spend/v1", &[&self.binding, &self.anchor, &self.table_root, made.as_flattened(), &h.to_le_bytes()], &[&secret[..]]);
        let dummies = self.dummies(&mut rng);
        let helds: [Held; 2] = std::array::from_fn(|i| self.inputs[i].as_ref().map_or(dummies[i], |x| x.held));
        let keys = helds.map(|x| x.key(&self.scope));
        let values = keys.map(|k| Values {
            now: (0..=s.levels).map(|l| routed_value(&k, l, h >> l)).collect(),
            next: (0..=s.levels).map(|l| routed_value(&k, l, (h + 1) >> l)).collect(),
        });
        let asset = if self.out == 0 { ZERO } else { self.asset };
        let mut a = Advice(Zeroizing::new(Vec::with_capacity(s.advice_words())));
        a.hash(&self.asset);
        for (i, held) in helds.iter().enumerate() {
            let input = self.inputs[i].as_ref();
            let born = held.born().ok_or("an input that is not a routed note")?;
            a.mask(input.is_none());
            [&held.sk, &held.guard, &held.note.asset_id].into_iter().for_each(|x| a.hash(x));
            a.word(held.note.amount);
            a.word(born);
            a.0.extend(held.note.salt.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))));
            a.word(held.at);
            // The note tree's path: a dummy's is of zeros, at the places its slot's low bits name.
            let none = vec![QuadStep { position: 0, siblings: [ZERO; 3] }; s.note_depth];
            let path = input.map_or(&none, |x| &x.path);
            let cover = input.map_or(&[][..], |x| &x.cover);
            if path.len() != s.note_depth || cover.len() > s.slots {
                return Err("a note older than the circuit's slots reach, or a path of another tree".into());
            }
            path.iter().fold(held.note.commitment(), |cur, step| a.quad(step, &cur));
            for t in 0..s.slots {
                a.slot(s, cover.get(t))?;
            }
        }
        for n in &self.made {
            a.word(n.amount);
            [&n.owner_root, &n.app_tag].into_iter().for_each(|x| a.hash(x));
            a.0.extend(n.salt.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))));
        }
        let public = statement(&[&self.anchor, &self.scope, &self.table_root], h, &asset, self.out, &[&made[0], &made[1], &self.binding], &values);
        let witness = circuit.witness(&public, &a.0)?;
        let proof = prove_slab_circuit(&circuit.slab, &public, &witness, &self.binding, profile, Destination::Offchain, &mut rng).map_err(|e| format!("a routed spend: {e:?}"))?;
        Ok(RoutedSpend { anchor: self.anchor, horizon: h, asset, out: self.out, made, values, proof })
    }
}

// --- Paying a routed note to an address ---

/// A routed note paid to a diversified ML-KEM-1024 address: the encapsulation, and the note's asset, amount and birth epoch
/// under its key. The salt is drawn from the key and the owner root is the address's, so whoever decapsulates has the whole
/// note and checks it against the commitment, which is public.
#[derive(Clone, Debug)]
pub struct RoutedRecord {
    pub kem: Box<[u8; CT_BYTES]>,
    pub body: [u8; 48],
    pub cm: Hash,
}

fn record_keys(k: &[u8; 32]) -> ([u8; 24], [u8; 48]) {
    let mut out = [0u8; 72];
    shake256_parts(&[b"solana-squared.routed-record/v1", k], &mut out);
    (out[..24].try_into().expect("24 bytes"), out[24..].try_into().expect("48 bytes"))
}

/// Pay `amount` of `asset` to `addr` as a note born in `born`: the note, and the record its owner finds it by. `m` is the payer's
/// fresh randomness.
pub fn pay_routed(addr: &Address, asset: Hash, amount: u64, born: u64, m: &[u8; 32]) -> Result<(DrgPool5Note, RoutedRecord), String> {
    let (k, kem) = encapsulate(addr, m).map_err(|e| format!("an address: {e:?}"))?;
    let (salt, pad) = record_keys(&k);
    let note = routed_note(asset, amount, addr.owner_root(), born, salt);
    let mut body = [0u8; 48];
    body[..32].copy_from_slice(&asset);
    body[32..40].copy_from_slice(&amount.to_le_bytes());
    body[40..].copy_from_slice(&born.to_le_bytes());
    body.iter_mut().zip(pad).for_each(|(b, p)| *b ^= p);
    Ok((note, RoutedRecord { kem: Box::new(kem), body, cm: note.commitment() }))
}

impl RoutedRecord {
    /// The note and its guardian root, when it is paid to an address of `wallet`: `sk` is the key whose `pool5_pk_prf` the wallet
    /// was made with.
    pub fn open(&self, wallet: &Wallet, sk: &Hash) -> Option<(DrgPool5Note, Hash)> {
        let (d, k) = wallet.decapsulate(&self.kem)?;
        let (salt, pad) = record_keys(&k);
        let body: [u8; 48] = std::array::from_fn(|i| self.body[i] ^ pad[i]);
        let n = |i: usize| u64::from_le_bytes(body[i..i + 8].try_into().expect("8 bytes"));
        let guard = wallet.guardian_root(&d);
        let owner = pool5_owner_root(&pool5_pk_prf(sk), &guard);
        let note = routed_note(body[..32].try_into().expect("32 bytes"), n(32), owner, n(40), salt);
        (note.commitment() == self.cm).then_some((note, guard))
    }
}

// --- A wallet's history, from what everybody is sent ---

/// A wallet's openings, kept from closed blocks alone.
///
/// What it asks of whoever keeps the trees is [`Self::request`]: every block that closed since it last asked. That is a function
/// of two epochs, the same for every wallet that was away as long, whatever notes it holds or was paid meanwhile. From the blocks
/// it rebuilds each tree, checks the roots against the validator's table root, and makes for each note it holds the interval
/// openings of [`cover`]`(L, born, now)`; a block's openings that a later cover has no use for are dropped. A note whose value a
/// block holds was spent, and the wallet learns it here.
#[derive(Clone, Debug)]
pub struct ObliviousHorizonSync {
    shape: Shape,
    scope: Hash,
    synced: u64,
    table: Table,
    notes: Vec<(Held, u64, BTreeMap<Block, Opened>)>,
}

impl ObliviousHorizonSync {
    /// A wallet that begins where the ladder does, at `epoch`.
    pub fn new(shape: Shape, scope: Hash, epoch: u64) -> Self {
        ObliviousHorizonSync { shape, scope, synced: epoch, table: Table::new(shape.table_depth), notes: Vec::new() }
    }

    /// A wallet that begins at `epoch` of a ladder under way, from the validator's table of closed roots as it is then
    /// (public: [`Ladder::table`]). `None` when the table is not of that root.
    pub fn joining(shape: Shape, scope: Hash, epoch: u64, table: Table, table_root: &Hash) -> Option<Self> {
        (table.root() == *table_root).then(|| ObliviousHorizonSync { shape, scope, synced: epoch, table, notes: Vec::new() })
    }

    /// Reject a wallet for another account before changing which notes it holds.
    pub fn belongs_to(&self, shape: Shape, scope: &Hash) -> bool {
        self.shape == shape && self.scope == *scope
    }

    /// The epoch it has every closed block up to.
    pub fn synced(&self) -> u64 {
        self.synced
    }

    /// The blocks to ask for to reach epoch `now`: all that closed since. Nothing of the wallet's notes is in it.
    pub fn request(&self, now: u64) -> Vec<Block> {
        closing(self.shape.levels, self.synced, now)
    }

    /// Hold a routed note born at or after the last sync: the blocks of its cover are yet to close. A note born before has blocks
    /// the wallet let go ([`Self::hold_back`]).
    pub fn hold(&mut self, held: Held) -> Result<(), String> {
        let born = held.born().ok_or("not a routed note")?;
        if born < self.synced {
            return Err(format!("a note born in {born}, before the blocks held from {}", self.synced));
        }
        self.notes.push((held, born, BTreeMap::new()));
        Ok(())
    }

    /// The blocks to ask for to hold a note found late: all that closed from `from` to the last sync. `from` is the asker's to
    /// choose at or before the note's birth; the further back, the less it says of when the note was paid.
    pub fn request_back(&self, from: u64) -> Vec<Block> {
        closing(self.shape.levels, from.min(self.synced), self.synced)
    }

    /// Hold a note born before the last sync, from the blocks of [`Self::request_back`]`(from)`, each against the root the
    /// wallet's table has for it. Refused when the note was spent, or its cover has more blocks than a spend has slots.
    pub fn hold_back(&mut self, held: Held, from: u64, buckets: &[Bucket]) -> Result<(), String> {
        let born = held.born().ok_or("not a routed note")?;
        let asked = self.request_back(from);
        if born < from || asked.len() != buckets.len() || asked.iter().zip(buckets).any(|(b, got)| *b != got.block) {
            return Err("not the blocks that closed since before the note".into());
        }
        let mut trees = BTreeMap::new();
        for b in buckets {
            let t = GapTree::of(self.shape.gap_depth, &b.leaves).filter(|t| t.root() == self.table.get(self.shape.place(&b.block))).ok_or("a block that is not the validator's")?;
            trees.insert(b.block, t);
        }
        let key = held.key(&self.scope);
        let need = cover(self.shape.levels, born.min(self.synced), self.synced);
        if need.len() > self.shape.slots {
            return Err("a note older than a spend's slots reach".into());
        }
        let have: Option<BTreeMap<Block, Opened>> = need.iter().map(|b| Some((*b, trees.get(b)?.open(&routed_value(&key, b.level, b.run))?))).collect();
        self.notes.push((held, born, have.ok_or("a note that was spent")?));
        Ok(())
    }

    /// Take the blocks of [`Self::request`]`(now)`, in its order, against the validator's table root at `now`. Returns the notes
    /// found spent, which the wallet holds no more. Nothing changes when a block is missing or the roots do not make the table's.
    pub fn absorb(&mut self, now: u64, buckets: &[Bucket], table_root: &Hash) -> Result<Vec<Held>, String> {
        let asked = self.request(now);
        if asked.len() != buckets.len() || asked.iter().zip(buckets).any(|(b, got)| *b != got.block) {
            return Err("not the blocks that closed since".into());
        }
        let trees: BTreeMap<Block, GapTree> =
            buckets.iter().map(|b| Some((b.block, GapTree::of(self.shape.gap_depth, &b.leaves)?))).collect::<Option<_>>().ok_or("a block with more gaps than slots")?;
        let mut table = self.table.clone();
        trees.iter().for_each(|(b, t)| table.set(self.shape.place(b), t.root()));
        if table.root() != *table_root {
            return Err("blocks that are not the validator's".into());
        }
        let (mut kept, mut spent) = (Vec::new(), Vec::new());
        for (held, born, have) in &self.notes {
            let key = held.key(&self.scope);
            let need = cover(self.shape.levels, (*born).min(now), now);
            // A block of the new cover is one the wallet has an opening in, or closed since it last asked.
            let mut next = BTreeMap::new();
            for b in &need {
                let opened = match have.get(b) {
                    Some(o) => Some(o.clone()),
                    None => trees.get(b).ok_or("a block of a cover that did not close since")?.open(&routed_value(&key, b.level, b.run)),
                };
                match opened {
                    Some(o) => drop(next.insert(*b, o)),
                    // The block holds the note's value: it was spent there.
                    None => break,
                }
            }
            if next.len() == need.len() { kept.push((*held, *born, next)) } else { spent.push(*held) }
        }
        (self.table, self.notes, self.synced) = (table, kept, now);
        Ok(spent)
    }

    /// The notes held.
    pub fn held(&self) -> impl Iterator<Item = &Held> {
        self.notes.iter().map(|n| &n.0)
    }

    /// The table root the wallet's openings are under: the validator's at [`Self::synced`].
    pub fn table_root(&self) -> Hash {
        self.table.root()
    }

    /// The cover of the note at `at` of the note tree, at the horizon [`Self::synced`]: what a spend of it shows. `None` when
    /// the wallet does not hold it or its cover has more blocks than the circuit's slots (the note is renewed first).
    pub fn cover_of(&self, at: u64) -> Option<Vec<Slot>> {
        let (_, born, have) = self.notes.iter().find(|n| n.0.at == at)?;
        let blocks = cover(self.shape.levels, (*born).min(self.synced), self.synced);
        (blocks.len() <= self.shape.slots).then_some(())?;
        blocks.iter().map(|b| Some(Slot { block: *b, opened: have.get(b)?.clone(), table: self.table.path(self.shape.place(b)) })).collect()
    }
}

#[cfg(test)]
mod tests {
    use dreggference_wire::pool5::SparsePool5Tree;

    use super::*;

    const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
    const SCOPE: Hash = [7; 32];
    const BINDING: Hash = [9; 32];
    const ASSET: Hash = [3; 32];

    fn h(tag: u8, i: u64) -> Hash {
        hash32(b"test", &[&[tag], &i.to_le_bytes()])
    }

    /// A validator, whoever keeps the trees, and the note tree of an account with every root it had.
    struct World {
        ladder: Ladder,
        trees: Trees,
        notes: SparsePool5Tree,
        anchors: Vec<Hash>,
    }

    impl World {
        fn new() -> Self {
            let s = Shape::TEST;
            let notes = SparsePool5Tree::new(s.note_depth).unwrap();
            World { ladder: Ladder::starting(s, SCOPE, 0), trees: Trees::starting(s, 0), anchors: vec![notes.root()], notes }
        }

        /// Put a commitment in the note tree; its slot.
        fn plant(&mut self, cm: Hash) -> u64 {
            let (at, root) = self.notes.insert(cm).unwrap();
            self.anchors.push(root);
            at.into()
        }

        /// A note of `amount` under a fresh key, born now, in the note tree.
        fn mint(&mut self, i: u64, amount: u64) -> Held {
            let (sk, guard) = (h(1, i), h(2, i));
            let note = routed_note(ASSET, amount, pool5_owner_root(&pool5_pk_prf(&sk), &guard), self.ladder.epoch(), h(3, i)[..24].try_into().unwrap());
            Held { note, sk, guard, at: self.plant(note.commitment()) }
        }

        fn accept(&self, spend: &RoutedSpend) -> Result<(), Refused> {
            self.ladder.accept(Circuit::test(), spend, &self.anchors, &BINDING, PROFILE)
        }

        fn end_epoch(&mut self) {
            self.ladder.end_epoch();
            self.trees.end_epoch();
        }

        /// Bring a wallet to the current epoch by what [`ObliviousHorizonSync::request`] asks.
        fn sync(&self, w: &mut ObliviousHorizonSync) -> Vec<Held> {
            let now = self.ladder.epoch();
            let buckets: Vec<Bucket> = w.request(now).iter().map(|b| self.trees.bucket(b).unwrap()).collect();
            w.absorb(now, &buckets, &self.ladder.table_root(now).unwrap()).unwrap()
        }

        /// A spend of the notes at `ats` (one or two) held by `w`, making `made`, at the wallet's horizon.
        fn spending(&self, w: &ObliviousHorizonSync, ats: &[u64], made: [DrgPool5Note; 2], out: u64) -> Spending {
            let input = |at: &u64| {
                let held = *w.held().find(|x| x.at == *at).unwrap();
                Input { held, path: self.notes.opening(*at as u32).unwrap().0, cover: w.cover_of(*at).unwrap() }
            };
            let mut inputs = ats.iter().map(input);
            Spending {
                scope: SCOPE,
                binding: BINDING,
                anchor: self.notes.root(),
                table_root: w.table_root(),
                horizon: w.synced(),
                inputs: [inputs.next(), inputs.next()],
                asset: ASSET,
                made,
                out,
            }
        }

        fn take(&mut self, spend: &RoutedSpend) -> Result<(), Refused> {
            self.accept(spend)?;
            let ws = self.trees.insert(spend).ok_or(Refused::Insert(0))?;
            self.ladder.commit(spend, &ws)
        }
    }

    fn made(i: u64, born: u64, amounts: [u64; 2]) -> [DrgPool5Note; 2] {
        std::array::from_fn(|k| routed_note(ASSET, amounts[k], h(4, 2 * i + k as u64), born, h(5, 2 * i + k as u64)[..24].try_into().unwrap()))
    }

    fn contains(hay: &[u8], needle: &[u8]) -> bool {
        hay.windows(needle.len()).any(|w| w == needle)
    }

    /// Whether nobody takes it: the prover finds no witness, or the validator refuses what it made.
    fn refused(world: &World, s: &Spending) -> bool {
        match s.prove(Circuit::test(), PROFILE, [5; 32]) {
            Err(_) => true,
            Ok(spend) => world.accept(&spend).is_err(),
        }
    }

    #[test]
    fn the_layout_is_the_emitted_circuits() {
        for c in [Circuit::test(), Circuit::l8()] {
            assert_eq!(c.slab.pub_io_len(), c.shape.public_words());
            // Lean `runInputs`: the run file names as many inputs as the public words and the prover's.
            let inputs = u32::from_le_bytes(c.run[8..12].try_into().unwrap()) as usize;
            assert_eq!(inputs, c.shape.public_words() + c.shape.advice_words());
        }
        assert_ne!(Circuit::test().digest(), Circuit::l8().digest());
    }

    #[test]
    fn bulk_gap_rows_match_incremental_paths() {
        let mut t = GapTree::new(9);
        for n in 1..=512 {
            if matches!(n, 1 | 2 | 3 | 7 | 8 | 9 | 257 | 512) {
                let bulk = GapTree::of(9, t.leaves()).unwrap();
                assert_eq!(bulk.root(), t.root());
                assert_eq!(bulk.by_lo, t.by_lo);
                for i in 0..n {
                    assert_eq!(bulk.path(i), t.path(i));
                }
            }
            if n < 512 {
                t.insert(&h(8, n)).unwrap();
            }
        }
    }

    #[test]
    fn a_gap_tree_takes_each_value_once_and_its_witnesses_are_the_validators() {
        let mut t = GapTree::new(4);
        let (mut root, mut next) = (t.root(), 1u64);
        let vals: Vec<Hash> = (0..9).map(|i| h(6, i)).collect();
        for x in &vals {
            let o = t.open(x).unwrap();
            assert!(o.check(4, &root, x));
            let w = t.insert(x).unwrap();
            (root, next) = verify_gap_insert(4, &root, next, x, &w).unwrap();
            assert_eq!((root, next as usize), (t.root(), t.leaves().len()));
            assert!(t.open(x).is_none() && t.insert(x).is_none());
            // The same witness does not insert another value, and not into the tree it left.
            assert!(verify_gap_insert(4, &root, next, x, &w).is_none());
        }
        assert_eq!(GapTree::of(4, t.leaves()).unwrap().root(), root);
        // An opening of a value the tree holds is not made by moving a gap's end: the leaf is another.
        let held = vals[3];
        let mut forged = t.open(&h(6, 100)).unwrap();
        (forged.lo, forged.hi) = (ZERO, MAX);
        assert!(!forged.check(4, &root, &held));
    }

    /// Eight epochs of a ladder of three levels. Notes are spent by proof, alone and two at a time, at the horizon of the epoch
    /// and of the one before; a note spent is refused in the same epoch, in the next, and after its block has closed; a later
    /// birth epoch, another note's opening and a value outside its gap find no proof. What is sent names no key, commitment or
    /// slot. (Its statement and circuit are the same for a note of any age; a proof's length is not a constant, since the
    /// openings of the queries that fall together are sent once.)
    #[test]
    fn routed_notes_are_spent_by_proof_once() {
        let mut world = World::new();
        let mut wallet = ObliviousHorizonSync::new(Shape::TEST, SCOPE, 0);
        let (a, b) = (world.mint(0, 70), world.mint(1, 30));
        wallet.hold(a).unwrap();
        wallet.hold(b).unwrap();
        for _ in 0..3 {
            world.end_epoch();
        }
        assert!(world.sync(&mut wallet).is_empty());
        // `a`, born in 0, at horizon 3: the cover is two blocks, the second input is of nothing, 20 leave.
        let first = world.spending(&wallet, &[a.at], made(0, 3, [45, 5]), 20);
        assert_eq!(first.inputs[0].as_ref().unwrap().cover.len(), 2);
        let spend = first.prove(Circuit::test(), PROFILE, [1; 32]).unwrap();
        let sent = spend.to_bytes();
        let key = a.key(&SCOPE);
        for secret in [&a.sk[..], &key, &a.note.commitment(), &a.guard, &a.note.salt] {
            assert!(!contains(&sent, secret));
        }
        let read = RoutedSpend::from_bytes(&Shape::TEST, &sent).unwrap();
        assert_eq!((read.values.clone(), read.made, read.out, read.asset), (spend.values.clone(), spend.made, 20, ASSET));
        // Conservation: 70 in, 45 + 5 + 21 out has no proof. Nor is the spend taken under another binding, under the scope of
        // another ladder, or against a note root the tree never had.
        assert!(refused(&world, &world.spending(&wallet, &[a.at], made(0, 3, [45, 5]), 21)));
        assert!(matches!(world.ladder.accept(Circuit::test(), &read, &world.anchors, &[8; 32], PROFILE), Err(Refused::Proof(_))));
        let elsewhere = Ladder { scope: [6; 32], ..world.ladder.clone() };
        assert!(matches!(elsewhere.accept(Circuit::test(), &read, &world.anchors, &BINDING, PROFILE), Err(Refused::Proof(_))));
        assert_eq!(world.ladder.accept(Circuit::test(), &read, &[[1; 32]], &BINDING, PROFILE), Err(Refused::Anchor));
        // A second spend of the same note, checked now and held back: both are accepted while neither is recorded.
        let held_back = world.spending(&wallet, &[a.at], made(9, 3, [70, 0]), 0).prove(Circuit::test(), PROFILE, [6; 32]).unwrap();
        world.accept(&held_back).unwrap();
        let mut incomplete = world.trees.clone().insert(&read).unwrap();
        incomplete[1].pop();
        let before = world.ladder.open.clone();
        assert_eq!(world.ladder.commit(&read, &incomplete), Err(Refused::Insert(0)));
        assert!(world.ladder.current.is_empty());
        assert_eq!(world.ladder.open, before);
        world.take(&read).unwrap();
        // The values it published are the note's, of the epoch it was mined in, in each level's open block.
        assert_eq!(spend.values[0].now, (0..=2).map(|l| routed_value(&key, l, 3 >> l)).collect::<Vec<_>>());
        // Again in the same epoch: the validator holds the value.
        assert_eq!(world.accept(&spend), Err(Refused::Spent(3)));
        assert_eq!(world.accept(&held_back), Err(Refused::Spent(3)));
        // A note made by the spend, born in 3, joins the tree.
        let c_note = made(0, 3, [45, 5])[0];
        let c_at = world.plant(c_note.commitment());
        world.end_epoch();
        // In the next epoch at the old horizon: the previous epoch's values refuse it. Epoch 4 begins a block at every level, so
        // the open blocks would take the held-back spend's values: recording it asks the held values again, and refuses.
        assert_eq!(world.accept(&spend), Err(Refused::Spent(3)));
        let fresh_blocks = world.trees.clone().insert(&held_back).expect("every block of epoch 4 is new");
        assert_eq!(world.ladder.clone().commit(&held_back, &fresh_blocks), Err(Refused::Spent(3)));
        world.end_epoch();
        // Epoch 5. The wallet learns from the blocks that `a` is spent, and holds no opening of it.
        let gone = world.sync(&mut wallet);
        assert_eq!(gone.iter().map(|x| x.at).collect::<Vec<_>>(), vec![a.at]);
        assert!(wallet.cover_of(a.at).is_none());
        // The old proof is out of its window.
        assert_eq!(world.accept(&spend), Err(Refused::Horizon));
        // `a` once more at horizon 5, with `b`'s openings where it has none of its own: its value is not in those gaps.
        let b_cover = wallet.cover_of(b.at).unwrap();
        let again = Spending { inputs: [Some(Input { held: a, path: world.notes.opening(a.at as u32).unwrap().0, cover: b_cover.clone() }), None], ..world.spending(&wallet, &[b.at], made(1, 5, [70, 0]), 0) };
        assert!(refused(&world, &again));
        // `a` under a later birth epoch, to leave out the block of epoch 3: the commitment in the tree names epoch 0.
        let mut late = a;
        late.note.app_tag = routed_tag(4);
        let skip: Vec<Slot> = cover(2, 4, 5).iter().map(|blk| Slot { block: *blk, opened: GapTree::of(4, &world.trees.bucket(blk).unwrap().leaves).unwrap().open(&routed_value(&key, blk.level, blk.run)).unwrap(), table: wallet.table.path(Shape::TEST.place(blk)) }).collect();
        let forged = Spending { inputs: [Some(Input { held: late, path: world.notes.opening(a.at as u32).unwrap().0, cover: skip }), None], ..world.spending(&wallet, &[b.at], made(1, 5, [70, 0]), 0) };
        assert!(refused(&world, &forged));
        // A note born before the blocks the wallet holds is found late: its cover needs blocks the wallet let go, which it asks
        // for from an epoch of its choosing at or before the note's.
        let old = Held { note: c_note, sk: h(1, 99), guard: h(2, 99), at: c_at };
        let mut finder = wallet.clone();
        assert!(finder.hold(old).is_err());
        let back: Vec<Bucket> = finder.request_back(0).iter().map(|b| world.trees.bucket(b).unwrap()).collect();
        assert!(finder.hold_back(old, 4, &back).is_err(), "from an epoch after the note's");
        finder.hold_back(old, 0, &back).unwrap();
        assert_eq!(finder.cover_of(c_at).unwrap().iter().map(|s| s.block).collect::<Vec<_>>(), cover(2, 3, 5));
        // The spent note is not held back into a wallet either.
        assert!(finder.hold_back(a, 0, &back).is_err());
        // `b` (born in 0) and a note paid in epoch 5, together, into one note.
        let owner_sk = h(1, 7);
        let owner_guard = h(2, 7);
        let paid = routed_note(ASSET, 45, pool5_owner_root(&pool5_pk_prf(&owner_sk), &owner_guard), 5, h(3, 7)[..24].try_into().unwrap());
        let d = Held { note: paid, sk: owner_sk, guard: owner_guard, at: world.plant(paid.commitment()) };
        wallet.hold(d).unwrap();
        world.end_epoch();
        assert!(world.sync(&mut wallet).is_empty());
        let both = world.spending(&wallet, &[b.at, d.at], made(2, 6, [75, 0]), 0);
        let two = both.prove(Circuit::test(), PROFILE, [2; 32]).unwrap();
        assert_eq!(two.asset, ZERO);
        world.take(&two).unwrap();
        assert!(matches!(world.take(&two), Err(Refused::Spent(6))));
        // What the validator holds: the values of two epochs, a root for each closed block, three open blocks.
        let (active, closed, open) = world.ladder.footprint();
        assert_eq!((closed, open), (6 + 3 + 1, 3));
        assert!(active <= 6);
    }

    /// Two wallets that hold different notes, and one that holds none, ask for the same blocks; a wallet away for six epochs is
    /// paid at its address meanwhile, comes back, takes the blocks, finds its notes and spends one.
    #[test]
    fn a_wallet_away_asks_for_what_every_wallet_asks() {
        let mut world = World::new();
        let sk = h(1, 50);
        let kem = Wallet::from_seed(&h(8, 0), &pool5_pk_prf(&sk));
        let addr = kem.address(&kem.index(&[4; 8]));
        let (mut away, mut other, idle) = (ObliviousHorizonSync::new(Shape::TEST, SCOPE, 0), ObliviousHorizonSync::new(Shape::TEST, SCOPE, 0), ObliviousHorizonSync::new(Shape::TEST, SCOPE, 0));
        let mine = world.mint(0, 10);
        other.hold(mine).unwrap();
        let mut records = Vec::new();
        for epoch in 0..6u64 {
            if epoch == 2 {
                // Paid while away: a routed note of 25 born now, under the wallet's address.
                let (note, record) = pay_routed(&addr, ASSET, 25, epoch, &h(9, 0)).unwrap();
                records.push((world.plant(note.commitment()), record));
            }
            if epoch == 4 {
                // Somebody else's spend goes by.
                world.sync(&mut other);
                let s = world.spending(&other, &[mine.at], made(3, 4, [10, 0]), 0).prove(Circuit::test(), PROFILE, [3; 32]).unwrap();
                world.take(&s).unwrap();
            }
            world.end_epoch();
        }
        // The request is of the two epochs alone.
        assert_eq!(away.request(6), idle.request(6));
        assert_eq!(away.request(6), closing(2, 0, 6));
        assert_ne!(other.request(6), away.request(6), "a wallet that asked at epoch 4 asks for less");
        // The records are opened by the address's wallet alone, and name the birth epoch.
        let found: Vec<Held> = records.iter().filter_map(|(at, r)| r.open(&kem, &sk).map(|(note, guard)| Held { note, sk, guard, at: *at })).collect();
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].born(), found[0].note.amount), (Some(2), 25));
        assert!(records[0].1.open(&Wallet::from_seed(&h(8, 1), &pool5_pk_prf(&sk)), &sk).is_none());
        away.hold(found[0]).unwrap();
        // Blocks that are not the validator's are not taken, and leave the wallet where it was.
        let now = world.ladder.epoch();
        let mut buckets: Vec<Bucket> = away.request(now).iter().map(|b| world.trees.bucket(b).unwrap()).collect();
        let good = buckets.clone();
        buckets[4].leaves[0].1[0] ^= 1;
        assert!(away.absorb(now, &buckets, &world.ladder.table_root(now).unwrap()).is_err());
        assert!(away.absorb(now, &good[1..], &world.ladder.table_root(now).unwrap()).is_err());
        assert_eq!(away.synced(), 0);
        assert!(away.absorb(now, &good, &world.ladder.table_root(now).unwrap()).unwrap().is_empty());
        eprintln!("six epochs away: {} blocks, {} bytes", good.len(), good.iter().map(Bucket::bytes).sum::<usize>());
        // Born in 2, horizon 6: two blocks, `(1, 1)` and `(1, 2)`.
        assert_eq!(away.cover_of(found[0].at).unwrap().iter().map(|s| s.block).collect::<Vec<_>>(), cover(2, 2, 6));
        let s = world.spending(&away, &[found[0].at], made(4, 6, [20, 0]), 5).prove(Circuit::test(), PROFILE, [4; 32]).unwrap();
        world.take(&s).unwrap();
        // A wallet that begins here takes the validator's table as it is, and from then on asks what the others ask.
        let table = Table::of(Shape::TEST.table_depth, &world.ladder.table().leaves());
        assert!(ObliviousHorizonSync::joining(Shape::TEST, SCOPE, 6, table.clone(), &[0; 32]).is_none());
        let mut late = ObliviousHorizonSync::joining(Shape::TEST, SCOPE, 6, table, &world.ladder.table_root(6).unwrap()).unwrap();
        world.end_epoch();
        assert_eq!(late.request(7), away.request(7));
        assert!(world.sync(&mut late).is_empty() && world.sync(&mut away).len() == 1, "the note the wallet spent is held no more");
        assert_eq!(late.table_root(), away.table_root());
    }
}

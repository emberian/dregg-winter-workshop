// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ouroboros Samasika: who may make the block of a slot, what a header says of its chain, and which of two chains to take.
//!
//! The rules are Lean's `PanZk.Zkvm.Samasika` in Rust, function by function: [`Params`], [`Summary`] with [`Summary::step`],
//! [`threshold_value`], [`better_chain`], [`canonical_tip`], and [`ForkCert`] with [`better_with`]. A block's header ([`Header`]) is a chain's summary and the root of the
//! ledger it leaves, or of what determines that ledger, as a batch whose orders are still sealed does; its root is the block's hash.
//!
//! **A win** is private until its block is out. A producer's key is a hash of a secret ([`VrfSecretKey`]), committed beside their stake
//! in L1's table ([`StakeTable`]); the output for a slot is the same keyed hash of the slot and the epoch's seed ([`evaluate_vrf`]), and it
//! wins when its first word is below [`threshold_value`]. [`SlotProof`] is a proof of Lean's `samasikaBook` that the header under one
//! root is one block after the header under another, by a producer in the table who won. It hides the key, the stake and the place. So a
//! node holds the last header and one proof a block, and no history (Lean `samasikaRegion_sound`, `samasikaSpan_fold_sound`).
//!
//! **Where two chains parted.** A header holds [`Summary::boundaries`], a hash chain of one [`Record`] for every sub-window boundary a
//! later block has passed. Whoever kept a chain's records (48 bytes each) shows another reader the ones since a shared one
//! ([`ForkCert`]); the reader hashes them up to the two headers and compares the chains in one window after the fork ([`better_with`],
//! Lean `better_long_iff`). A weak stretch before the fork is in both chains and does not enter.
//!
//! **One output a win.** A place in the table has one output for a seed and a slot (Lean `one_output`), so two blocks of one win show the
//! same [`Summary::last_vrf_out`].

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use zeroize::{Zeroize, ZeroizeOnDrop};

use super::step::{Root, chain, h};
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi};

const ZERO: Root = [0; 4];
/// `"SSQ/VRF/"`.
const VRF: u64 = u64::from_le_bytes(*b"SSQ/VRF/");
const FUEL: u64 = 1 << 32;
/// Levels of the stake table (Lean `stakeDepth`).
pub const STAKE_DEPTH: usize = 20;
/// Counts a header keeps: a window of ten sub-windows, and the current one before them.
pub const REGISTER: usize = 11;
/// Sub-windows in a window.
pub const WINDOW: u64 = 10;

// --- The clock and the density ---

/// Lean `Params`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub sub_window_slots: u64,
    pub slots_per_epoch: u64,
    /// The first slot of an epoch whose block no longer moves the next epoch's seed.
    pub seed_cutoff: u64,
    /// Windows that start before this sub-window are not measured.
    pub grace_sub_windows: u64,
    /// Sub-windows passed over after the one two chains fork in, before the window they are compared on.
    pub settle_sub_windows: u64,
    /// Sub-windows of that window.
    pub fork_sub_windows: u64,
}

/// Lean `ssqParams`: the ones [`SlotProof`] is about. `Samasika/Parameters.lean` says why these.
pub const SSQ: Params = Params { sub_window_slots: 1 << 14, slots_per_epoch: 63 << 14, seed_cutoff: 42 << 14, grace_sub_windows: 21, settle_sub_windows: 5, fork_sub_windows: 15 };

impl Params {
    pub fn sub_window(&self, slot: u64) -> u64 {
        slot / self.sub_window_slots
    }

    pub fn epoch_of(&self, slot: u64) -> u64 {
        slot / self.slots_per_epoch
    }

    pub fn in_seed_range(&self, slot: u64) -> bool {
        slot % self.slots_per_epoch < self.seed_cutoff
    }
}

/// What a chain's last block says of the whole chain (Lean `SamasikaSummary`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Summary {
    pub chain_length: u64,
    pub global_slot: u64,
    pub epoch: u64,
    pub slot_in_epoch: u64,
    /// The seed this epoch's slots are drawn with, and the one being gathered for the next.
    pub seed_eta: Root,
    pub next_seed_eta: Root,
    /// The stakes this epoch's slots are drawn with, and the next epoch's ([`StakeTable::commitment`]).
    pub staking_root: Root,
    pub next_staking_root: Root,
    pub staking_lock: Root,
    pub next_lock: Root,
    /// Blocks of the current sub-window, then of each of the ten before it.
    pub sub_windows: [u16; REGISTER],
    pub min_window_density: u64,
    pub last_vrf_out: Root,
    /// The hash chain of the boundary records ([`Record`]): one for every sub-window boundary a later block has passed.
    pub boundaries: Root,
}

/// What a block adds to its parent's summary (Lean `Block`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub slot: u64,
    pub vrf_out: Root,
    /// The root of the parent's header.
    pub parent_hash: Root,
    /// The stakes as the parent block leaves them: taken in only by an epoch's first block.
    pub parent_stakes: Root,
}

/// The counts after `d` sub-windows without a block (Lean `advance`).
fn advance(d: u64, r: &[u16; REGISTER]) -> [u16; REGISTER] {
    std::array::from_fn(|i| (i as u64).checked_sub(d).map_or(0, |j| r[j as usize]))
}

impl Summary {
    /// Lean `genesis`.
    pub fn genesis(p: &Params, seed: Root, stakes: Root, hash: Root) -> Self {
        let mut sub_windows = [0; REGISTER];
        sub_windows[0] = 1;
        Summary {
            chain_length: 1,
            global_slot: 0,
            epoch: 0,
            slot_in_epoch: 0,
            seed_eta: seed,
            next_seed_eta: seed,
            staking_root: stakes,
            next_staking_root: stakes,
            staking_lock: hash,
            next_lock: hash,
            sub_windows,
            min_window_density: WINDOW * p.sub_window_slots,
            last_vrf_out: ZERO,
            boundaries: ZERO,
        }
    }

    /// The minimum window density as of slot `now` (Lean `densityAt`).
    pub fn density_at(&self, p: &Params, now: u64) -> u64 {
        let c = p.sub_window(now);
        let d = c.saturating_sub(p.sub_window(self.global_slot));
        if d == 0 || c < p.grace_sub_windows + WINDOW {
            return self.min_window_density;
        }
        let finished = advance(d, &self.sub_windows)[1..].iter().map(|n| *n as u64).sum();
        self.min_window_density.min(finished)
    }

    /// The clock and density half of [`Self::step`] (Lean `stepDensity`); `None` when `slot` is not later, or a count leaves its sixteen bits.
    pub fn step_density(&self, p: &Params, slot: u64) -> Option<Self> {
        if slot <= self.global_slot {
            return None;
        }
        let mut sub_windows = advance(p.sub_window(slot) - p.sub_window(self.global_slot), &self.sub_windows);
        sub_windows[0] = sub_windows[0].checked_add(1)?;
        Some(Summary {
            chain_length: self.chain_length.checked_add(1)?,
            global_slot: slot,
            epoch: p.epoch_of(slot),
            slot_in_epoch: slot % p.slots_per_epoch,
            sub_windows,
            min_window_density: self.density_at(p, slot),
            ..*self
        })
    }

    /// The seed and the stakes the block of `slot` after this one is drawn with.
    pub fn drawn_with(&self, p: &Params, slot: u64) -> (Root, Root) {
        if p.epoch_of(slot) == self.epoch { (self.seed_eta, self.staking_root) } else { (self.next_seed_eta, self.next_staking_root) }
    }

    /// The summary after `b` (Lean `step`, whose `mix` is the ledger's compression).
    pub fn step(&self, p: &Params, b: &Block) -> Option<Self> {
        let next = self.step_density(p, b.slot)?;
        let crossing = next.epoch != self.epoch;
        let early = p.in_seed_range(b.slot);
        // This header is before the cutoff of the block's epoch, so it is that epoch's lock checkpoint so far (Lean `Params.parentEarly`).
        let parent_early = crossing || self.slot_in_epoch < p.seed_cutoff;
        let (seed_eta, staking_root) = self.drawn_with(p, b.slot);
        Some(Summary {
            seed_eta,
            next_seed_eta: if early { h(self.next_seed_eta, b.vrf_out) } else { self.next_seed_eta },
            staking_root,
            next_staking_root: if crossing { b.parent_stakes } else { self.next_staking_root },
            staking_lock: if !crossing {
                self.staking_lock
            } else if next.epoch == self.epoch + 1 && self.slot_in_epoch >= p.seed_cutoff {
                self.next_lock
            } else {
                b.parent_hash
            },
            next_lock: if parent_early { b.parent_hash } else { self.next_lock },
            last_vrf_out: b.vrf_out,
            boundaries: if self.passes(p, b.slot) { h(self.boundaries, self.record(b.parent_hash).leaf()) } else { self.boundaries },
            ..next
        })
    }

    /// Whether a block at `slot` is in a later sub-window than this one (Lean `Params.passes`): it then adds this block's record.
    pub fn passes(&self, p: &Params, slot: u64) -> bool {
        p.sub_window(self.global_slot) < p.sub_window(slot)
    }

    /// This block's record, `name` being its header's root.
    pub fn record(&self, name: Root) -> Record {
        Record { name, length: self.chain_length, slot: self.global_slot }
    }
}

/// A block's header (Lean `Head`): its chain's summary, and the root of the ledger it leaves or of what determines it. A proof takes that
/// root as it is ([`Left::ledger`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub summary: Summary,
    pub ledger: Root,
}

impl Header {
    /// Lean `Head.blocks`.
    pub fn blocks(&self) -> [Root; 11] {
        let s = &self.summary;
        let w = |i: usize| (0..4).map(|j| (s.sub_windows.get(4 * i + j).copied().unwrap_or(0) as u64) << (16 * j)).sum::<u64>();
        [
            [s.chain_length, s.global_slot, s.epoch, s.slot_in_epoch],
            [w(0), w(1), w(2), s.min_window_density],
            s.seed_eta,
            s.next_seed_eta,
            s.staking_root,
            s.next_staking_root,
            s.staking_lock,
            s.next_lock,
            s.last_vrf_out,
            self.ledger,
            s.boundaries,
        ]
    }

    /// The header that [`Self::blocks`] are of. The five unused lanes of the count words must be zero, so a header has one form.
    pub fn from_blocks(b: &[Root; 11]) -> Option<Self> {
        let lane = |i: usize| (b[1][i / 4] >> (16 * (i % 4))) as u16;
        let summary = Summary {
            chain_length: b[0][0],
            global_slot: b[0][1],
            epoch: b[0][2],
            slot_in_epoch: b[0][3],
            seed_eta: b[2],
            next_seed_eta: b[3],
            staking_root: b[4],
            next_staking_root: b[5],
            staking_lock: b[6],
            next_lock: b[7],
            sub_windows: std::array::from_fn(lane),
            min_window_density: b[1][3],
            last_vrf_out: b[8],
            boundaries: b[10],
        };
        (lane(REGISTER) == 0).then_some(Header { summary, ledger: b[9] })
    }

    pub fn to_bytes(&self) -> [u8; 352] {
        let mut out = [0; 352];
        self.blocks().as_flattened().iter().zip(out.chunks_mut(8)).for_each(|(w, c)| c.copy_from_slice(&w.to_le_bytes()));
        out
    }

    pub fn from_bytes(b: &[u8; 352]) -> Option<Self> {
        let word = |i: usize| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        Self::from_blocks(&std::array::from_fn(|i| std::array::from_fn(|j| word(4 * i + j))))
    }

    /// The block's hash, and what a [`SlotProof`] states.
    pub fn root(&self) -> Root {
        chain(&self.blocks())
    }
}

// --- Winning a slot ---

/// A producer's secret. Wiped when dropped, and never printed.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct VrfSecretKey(Root);

/// What the stake table commits for a producer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VrfPublicKey(pub Root);

impl VrfSecretKey {
    /// From 32 uniform bytes.
    pub fn new(mut bytes: [u8; 32]) -> Self {
        let key = VrfSecretKey(std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("8 bytes"))));
        bytes.zeroize();
        key
    }

    /// Lean `vrfPk`.
    pub fn public(&self) -> VrfPublicKey {
        VrfPublicKey(h(self.0, [VRF, u64::from_le_bytes(*b"PK\0\0\0\0\0\0"), 0, 0]))
    }
}

/// The output of `sk` at `slot` under the epoch's `seed` (Lean `vrfOut`).
pub fn evaluate_vrf(sk: &VrfSecretKey, seed: &Root, slot: u64) -> Root {
    h(sk.0, h([VRF, u64::from_le_bytes(*b"EVAL\0\0\0\0"), slot, 0], *seed))
}

/// The high half of a product of two 128-bit numbers.
const fn high(a: u128, b: u128) -> u128 {
    let (a1, a0, b1, b0) = (a >> 64, a as u64 as u128, b >> 64, b as u64 as u128);
    let mid = a1 * b0 + (a0 * b0 >> 64);
    let low = a0 * b1 + (mid as u64 as u128);
    a1 * b1 + (mid >> 64) + (low >> 64)
}

/// Lean `missTable`: the chance to miss with `d * 16^j` parts of `2^32`, over `2^64`.
const MISS: [[u64; 16]; 8] = {
    let mut t = [[u64::MAX; 16]; 8];
    // Lean `unitMiss`.
    let mut unit: u128 = 340_282_366_918_932_580_057_896_262_078_125_887_136;
    let mut j = 0;
    while j < 8 {
        let mut x = unit;
        let mut d = 1;
        while d < 16 {
            t[j][d] = (x >> 64) as u64;
            x = high(x, unit);
            d += 1;
        }
        unit = x;
        j += 1;
    }
    t
};

/// `stake` in parts of `2^32` of `total` (Lean `units`).
fn units(stake: u64, total: u64) -> u128 {
    ((stake as u128) << 32) / (total as u128 + 1)
}

/// How many of the `2^64` first words win a slot for `stake` of `total` (Lean `thresholdValue`): the chance is `1 - (39/40)^(stake/total)`.
pub fn threshold_value(stake: u64, total: u64) -> u64 {
    let q = units(stake, total);
    if q == 0 {
        return 0;
    }
    let digit = |j: usize| MISS[j][(q >> (4 * j) & 15) as usize];
    let miss = (1..8).fold(digit(0), |acc, j| (acc as u128 * digit(j) as u128 >> 64) as u64);
    0u64.wrapping_sub(128).saturating_sub(miss)
}

/// Lean `wins`.
pub fn threshold_check(out: &Root, stake: u64, total: u64) -> bool {
    out[0] < threshold_value(stake, total)
}

/// The producers' keys and stakes, as L1 commits them: a tree of [`STAKE_DEPTH`] levels whose leaf is `H(key, [stake, 0, 0, 0])`, an empty
/// place zero.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StakeTable {
    places: BTreeMap<u32, (VrfPublicKey, u64)>,
}

impl StakeTable {
    /// Put `key` with `stake` at `place`; without a stake the place is empty.
    pub fn set(&mut self, place: u32, key: VrfPublicKey, stake: u64) {
        assert!(place >> STAKE_DEPTH == 0, "a place of the table");
        if stake == 0 { self.places.remove(&place) } else { self.places.insert(place, (key, stake)) };
    }

    pub fn get(&self, place: u32) -> Option<&(VrfPublicKey, u64)> {
        self.places.get(&place)
    }

    pub fn iter(&self) -> impl Iterator<Item = (u32, VrfPublicKey, u64)> + '_ {
        self.places.iter().map(|(p, (k, s))| (*p, *k, *s))
    }

    pub fn total(&self) -> u64 {
        self.places.values().map(|v| v.1).sum()
    }

    /// The nodes of a level that are not empty, from the leaves up, and what an empty one is there.
    fn levels(&self) -> Vec<(BTreeMap<u32, Root>, Root)> {
        let leaves = self.places.iter().map(|(p, (k, s))| (*p, h(k.0, [*s, 0, 0, 0]))).collect();
        let mut levels = vec![(leaves, ZERO)];
        for l in 0..STAKE_DEPTH {
            let (nodes, none): &(BTreeMap<u32, Root>, Root) = &levels[l];
            let at = |i: u32| nodes.get(&i).copied().unwrap_or(*none);
            let up = nodes.keys().map(|i| (i / 2, h(at(i & !1), at(i | 1)))).collect();
            let none = h(*none, *none);
            levels.push((up, none));
        }
        levels
    }

    pub fn root(&self) -> Root {
        let (top, none) = self.levels().pop().expect("a level");
        top.get(&0).copied().unwrap_or(none)
    }

    /// What a header holds of the table: its root with its total (Lean `stakesOf`).
    pub fn commitment(&self) -> Root {
        h(self.root(), [self.total(), 0, 0, 0])
    }

    fn siblings(&self, place: u32) -> Vec<Root> {
        self.levels()[..STAKE_DEPTH].iter().enumerate().map(|(l, (nodes, none))| nodes.get(&(place >> l ^ 1)).copied().unwrap_or(*none)).collect()
    }
}

// --- Choosing a chain ---

/// A chain's last block (Lean `Tip`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tip {
    pub summary: Summary,
    pub hash: Root,
}

impl From<&Header> for Tip {
    fn from(h: &Header) -> Self {
        Tip { summary: h.summary, hash: h.root() }
    }
}

impl Tip {
    /// Length, then the last output, then the hash (Lean `tieRank`).
    fn rank(&self) -> (u64, Root, Root) {
        (self.summary.chain_length, self.summary.last_vrf_out, self.hash)
    }

    /// The lock checkpoint of the epoch before `now`'s (Lean `anchorAt`): the chain's last block before that epoch's cutoff, which a tip
    /// before it is itself (Lean `anchorAt_eq`).
    fn anchor(&self, p: &Params, now: u64) -> Root {
        let (e, s) = (p.epoch_of(now), &self.summary);
        if e <= s.epoch {
            s.staking_lock
        } else if e == s.epoch + 1 && s.slot_in_epoch >= p.seed_cutoff {
            s.next_lock
        } else {
            self.hash
        }
    }
}

/// Whether the chains part after a checkpoint both hold (Lean `shortRange`).
pub fn short_range(p: &Params, now: u64, a: &Tip, b: &Tip) -> bool {
    a.anchor(p, now) == b.anchor(p, now)
}

/// Whether `a` is strictly better than `b` at the reader's slot `now` (Lean `betterChain`): the longer of two that part late, the denser of
/// two that part early.
pub fn better_chain(p: &Params, now: u64, a: &Tip, b: &Tip) -> bool {
    if short_range(p, now, a, b) {
        a.rank() > b.rank()
    } else {
        (a.summary.density_at(p, now), a.rank()) > (b.summary.density_at(p, now), b.rank())
    }
}

/// Lean `selectChain`: `current` unless `candidate` is better. A candidate later than `now` is none.
pub fn select_chain(p: &Params, now: u64, current: &Tip, candidate: &Tip) -> Tip {
    if candidate.summary.global_slot <= now && better_chain(p, now, candidate, current) { *candidate } else { *current }
}

/// The tip to follow among all a reader has seen (Lean `canonicalTip`): the best of each class of late forks, then the densest of those.
/// It depends on which tips were seen, not on their order.
pub fn canonical_tip(p: &Params, now: u64, seen: &[Tip]) -> Option<Tip> {
    let known: Vec<_> = seen.iter().filter(|t| t.summary.global_slot <= now).collect();
    let best = |t: &&&Tip| known.iter().all(|u| !(short_range(p, now, t, u) && t.rank() < u.rank()));
    let champions: Vec<_> = known.iter().filter(best).copied().collect();
    champions.iter().find(|t| champions.iter().all(|u| u == *t || better_chain(p, now, t, u))).map(|t| **t)
}

// --- Where two chains parted ---

/// What a chain records of a sub-window boundary (Lean `Record`): the root of its last block before it, with the chain's length and slot
/// there. One record stands for every boundary up to the next block's sub-window, so an outage of any length is one record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    pub name: Root,
    pub length: u64,
    pub slot: u64,
}

impl Record {
    pub const BYTES: usize = 48;

    /// Lean `Record.leaf`.
    pub fn leaf(&self) -> Root {
        h(self.name, [self.length, self.slot, 0, 0])
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0; Self::BYTES];
        let words = self.name.iter().chain([&self.length, &self.slot]);
        words.zip(out.chunks_mut(8)).for_each(|(w, c)| c.copy_from_slice(&w.to_le_bytes()));
        out
    }

    pub fn from_bytes(b: &[u8; Self::BYTES]) -> Self {
        let word = |i: usize| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        Record { name: std::array::from_fn(word), length: word(4), slot: word(5) }
    }
}

/// The digest of `records` chained onto `before` (Lean `chainFrom` of their leaves): [`Summary::boundaries`] for a chain's own, from zero.
pub fn chain_records(before: Root, records: &[Record]) -> Root {
    records.iter().fold(before, |x, r| h(x, r.leaf()))
}

/// The records two chains have from a record of both on (Lean `ForkCert`): the digest of the ones before, the shared ones, and each
/// chain's own after them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ForkCert {
    pub before: Root,
    pub shared: Vec<Record>,
    pub left: Vec<Record>,
    pub right: Vec<Record>,
}

impl Tip {
    /// The tip's own record: what a boundary after it would record (Lean `Tip.mark`).
    pub fn mark(&self) -> Record {
        self.summary.record(self.hash)
    }
}

impl ForkCert {
    /// From two chains' whole records (Lean `ForkCert.between`).
    pub fn between(a: &[Record], b: &[Record]) -> Self {
        let n = a.iter().zip(b).take_while(|(x, y)| x == y).count();
        ForkCert { before: ZERO, shared: a[..n].to_vec(), left: a[n..].to_vec(), right: b[n..].to_vec() }
    }

    /// The same from the last shared record on, the digest of the ones before it in their place (Lean `ForkCert.short`): what is sent.
    pub fn short(mut self) -> Self {
        if let Some((last, rest)) = self.shared.split_last() {
            self.before = chain_records(self.before, rest);
            self.shared = vec![*last];
        }
        self
    }

    /// The same records for the two tips the other way round (Lean `ForkCert.swap`).
    pub fn swap(&self) -> Self {
        ForkCert { before: self.before, shared: self.shared.clone(), left: self.right.clone(), right: self.left.clone() }
    }

    fn marks(&self, own: &[Record], tip: &Tip) -> Vec<Record> {
        self.shared.iter().chain(own).copied().chain([tip.mark()]).collect()
    }

    fn first(own: &[Record], tip: &Tip) -> Record {
        own.first().copied().unwrap_or(tip.mark())
    }

    /// Lean `ForkCert.check`: the records hash up to both headers' digests, something is shared unless the records are whole, and the
    /// chains part.
    pub fn check(&self, a: &Tip, b: &Tip) -> bool {
        let digest = |own: &[Record]| chain_records(chain_records(self.before, &self.shared), own);
        digest(&self.left) == a.summary.boundaries
            && digest(&self.right) == b.summary.boundaries
            && (!self.shared.is_empty() || self.before == ZERO)
            && Self::first(&self.left, a) != Self::first(&self.right, b)
    }

    /// The first sub-window at whose end the two chains hold different blocks (Lean `forkAt`).
    pub fn fork_at(&self, p: &Params, a: &Tip, b: &Tip) -> u64 {
        p.sub_window(Self::first(&self.left, a).slot).min(p.sub_window(Self::first(&self.right, b).slot))
    }

    /// The boundary before the window compared, and the one that ends it (Lean `lo`, `hi`).
    fn bounds(&self, p: &Params, a: &Tip, b: &Tip) -> (u128, u128) {
        let lo = self.fork_at(p, a, b) as u128 + p.settle_sub_windows as u128;
        (lo, lo + p.fork_sub_windows as u128)
    }

    /// The window compared, as slots from the first to before the second (Lean `windowStart`, `windowEnd`).
    pub fn window(&self, p: &Params, a: &Tip, b: &Tip) -> (u128, u128) {
        let (lo, hi) = self.bounds(p, a, b);
        ((lo + 1) * p.sub_window_slots as u128, (hi + 1) * p.sub_window_slots as u128)
    }

    /// The blocks of each chain in the window (Lean `countLeft`, `countRight`; `ForkCert.counts` says they are those).
    pub fn counts(&self, p: &Params, a: &Tip, b: &Tip) -> (u64, u64) {
        let (lo, hi) = self.bounds(p, a, b);
        // Lean `countAt`: the length the last record at or before boundary `j` holds.
        let at = |marks: &[Record], j: u128| marks.iter().filter(|r| p.sub_window(r.slot) as u128 <= j).last().map_or(0, |r| r.length);
        let of = |marks: Vec<Record>| at(&marks, hi).saturating_sub(at(&marks, lo));
        (of(self.marks(&self.left, a)), of(self.marks(&self.right, b)))
    }

    /// Lean `ForkCert.prefers`: the left chain has more blocks in the window, or as many and the better rank.
    pub fn prefers(&self, p: &Params, a: &Tip, b: &Tip) -> bool {
        let (left, right) = self.counts(p, a, b);
        (left, a.rank()) > (right, b.rank())
    }
}

/// Whether `a` is strictly better than `b` (Lean `betterWith`): the longer of two that part late; of two that part early, the one with
/// more blocks in the window after the fork that `c` shows. Without a certificate that checks, neither is better.
pub fn better_with(p: &Params, now: u64, a: &Tip, b: &Tip, c: &ForkCert) -> bool {
    if short_range(p, now, a, b) { a.rank() > b.rank() } else { c.check(a, b) && c.prefers(p, a, b) }
}

/// Lean `selectWith`: `current` unless `candidate` is better; `c` has the current tip's records on the left. A candidate later than `now`
/// is none.
pub fn select_with(p: &Params, now: u64, current: &Tip, candidate: &Tip, c: &ForkCert) -> Tip {
    if candidate.summary.global_slot <= now && better_with(p, now, candidate, current, &c.swap()) { *candidate } else { *current }
}

// --- Proofs ---

/// The program, as Lean emits it.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/samasika_block.semstate")).expect("the emitted book of a block loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 0, nouts: 13 }));
        b
    })
}

/// A slot a producer won: what they need to make its block. It holds their secret.
#[derive(Clone)]
pub struct Win {
    pub slot: u64,
    pub vrf_out: Root,
    sk: VrfSecretKey,
    place: u32,
    stake: u64,
    total: u64,
    table: Root,
    siblings: Vec<Root>,
}

/// Whether the producer at `place` of `table` wins `slot` after the block `parent`. `table` is the one that slot is drawn with
/// ([`Summary::drawn_with`]): `None` for any other, as for a slot that is not won.
pub fn draw(p: &Params, sk: &VrfSecretKey, table: &StakeTable, place: u32, parent: &Summary, slot: u64) -> Option<Win> {
    let (seed, stakes) = parent.drawn_with(p, slot);
    let &(key, stake) = table.get(place)?;
    let vrf_out = evaluate_vrf(sk, &seed, slot);
    let won = slot > parent.global_slot && key == sk.public() && threshold_check(&vrf_out, stake, table.total()) && table.commitment() == stakes;
    won.then(|| Win { slot, vrf_out, sk: sk.clone(), place, stake, total: table.total(), table: table.root(), siblings: table.siblings(place) })
}

impl Win {
    /// The header of the block of this slot after `parent`, which leaves the ledger under `ledger`. `parent_stakes` are L1's now.
    pub fn header(&self, p: &Params, parent: &Header, ledger: Root, parent_stakes: Root) -> Option<Header> {
        let block = Block { slot: self.slot, vrf_out: self.vrf_out, parent_hash: parent.root(), parent_stakes };
        Some(Header { summary: parent.summary.step(p, &block)?, ledger })
    }

    /// The heap the book reads, cell by cell as `SamasikaBook.Program` lists them.
    fn arena(&self, parent: &Header, ledger: Root, parent_stakes: Root) -> Option<Vec<u64>> {
        let q = units(self.stake, self.total).try_into().ok()?;
        let mut a = parent.blocks().to_vec();
        a.extend([
            self.sk.0,
            [self.stake, self.total, q, self.place as u64],
            self.table,
            ledger,
            parent_stakes,
            [self.slot, SSQ.epoch_of(self.slot), self.slot % SSQ.slots_per_epoch, 0],
        ]);
        a.extend(&self.siblings);
        Some(a.concat())
    }

    /// Run the book on this block.
    pub fn run(&self, parent: &Header, ledger: Root, parent_stakes: Root) -> Result<(Header, SemExecution), SemVmError> {
        let refuse = |e: &str| SemVmError::Execution(e.into());
        let next = self.header(&SSQ, parent, ledger, parent_stakes).ok_or(refuse("a block that is not after its parent"))?;
        let arena = self.arena(parent, ledger, parent_stakes).ok_or(refuse("a stake above its total"))?;
        let exec = execute(&parent.root(), arena)?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != next.root() || exec.statement.outs != outs(parent, &next) {
            return Err(refuse("the book does not take this block"));
        }
        Ok((next, exec))
    }

    /// Prove the block that [`Self::header`] is of.
    pub fn prove(&self, parent: &Header, ledger: Root, parent_stakes: Root, profile: BinZkProfile, entropy: [u8; 32]) -> Result<(Header, SlotProof), SemVmError> {
        let (next, exec) = self.run(parent, ledger, parent_stakes)?;
        let proof = book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
        Ok((next, SlotProof { ret0: exec.statement.ret0, fuel_out: exec.statement.fuel_out, proof }))
    }
}

fn execute(pre: &Root, arena: Vec<u64>) -> Result<SemExecution, SemVmError> {
    book().execute_with_args(0, 0, 0, &[], FUEL, *pre, arena)
}

/// The outputs of the block between two headers (Lean `OneBlock`).
fn outs(parent: &Header, next: &Header) -> Vec<u64> {
    let (epoch, stakes) = taken(parent, next).unwrap_or((0, ZERO));
    [&[epoch][..], &stakes, &parent.ledger, &next.ledger].concat()
}

/// The stakes the block took in for the epoch after its own, with its epoch, when it is its epoch's first.
fn taken(parent: &Header, next: &Header) -> Option<(u64, Root)> {
    let s = &next.summary;
    (s.epoch != parent.summary.epoch).then_some((s.epoch, s.next_staking_root))
}

/// A proof that one header is one block after another, by a producer who won its slot.
#[derive(Clone, Debug)]
pub struct SlotProof {
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

/// What a receiver of a block still checks elsewhere: that the ledger ran from one root to the other, and that an epoch's first block took in
/// the stakes L1 had.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct Left {
    pub ledger: [Root; 2],
    /// The epoch the block opens, and the stakes it took in.
    pub stakes: Option<(u64, Root)>,
}

impl SlotProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.ret0.to_le_bytes()[..], &self.fuel_out.to_le_bytes(), &self.proof.to_bytes()].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (ret0, rest) = b.split_first_chunk()?;
        let (fuel_out, rest) = rest.split_first_chunk()?;
        Some(SlotProof { ret0: u64::from_le_bytes(*ret0), fuel_out: u64::from_le_bytes(*fuel_out), proof: SemVmZkProof::from_bytes(rest)? })
    }

    /// Check that `next` is one block after `parent` under [`SSQ`] (Lean `samasikaRegion_sound`).
    pub fn verify(&self, parent: &Header, next: &Header, profile: BinZkProfile) -> Result<Left, SemVmError> {
        let statement = SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: FUEL,
            pre_root: parent.root(),
            ret0: self.ret0,
            fuel_out: self.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: next.root(),
            args: Vec::new(),
            outs: outs(parent, next),
        };
        book().verify(&statement, &self.proof, &SemHidingPolicy::new(profile, Destination::Offchain))?;
        Ok(Left { ledger: [parent.ledger, next.ledger], stakes: taken(parent, next) })
    }
}

#[path = "samasika_span.rs"]
pub mod span;

#[cfg(test)]
#[path = "samasika_tests.rs"]
mod tests;

//! Backend (b): Circuit ORAM (Wang, Chan, Shi, CCS 2015) run by the three custodians over replicated shares, with
//! the gates of [`crate::mpc`] and a recursive position map that bottoms out in backend (a)'s scan RAM.
//!
//! ## State
//! For `N = 2^n` logical records of `W` words, tree `0` holds `N` blocks in a binary tree of `2^l` leaves,
//! `l = n - 1` (so `2^n - 1` buckets, as in the paper's analysis), buckets of `Z` slots, and a stash of `S` slots.
//! A slot is `(valid, id, leaf, data[W])`: `valid` is `0`/`1`, `id` stores `2 i + 1` for block `i` (so an empty slot,
//! all zero, never equals a target id, and the target id needs no reduction modulo `2^n`: `2 (i + k 2^n) + 1` and
//! `2 i + 1` agree modulo `2^(n + 1)`), `leaf` stores `ell - 2^l` (an empty slot reads as the sentinel leaf `2^l`,
//! outside every subtree), `data` the record. Every word is replicated-shared.
//!
//! Position map: block `i`'s leaf lives in entry `i mod 2^b` of block `i >> b` of tree `1` (blocks of `2^b` words),
//! whose leaves live in tree `2`, and so on until a tree's position map has at most `2^base_bits` records of `2^b`
//! words; that one is a scan RAM ([`crate::scan::DpfRam`], backend (a), with dealer-free DPF pairs from
//! [`crate::dkg`]).
//!
//! ## One access (`read`, `add` or `write` at a shared index `x`; all three do the same work)
//! 1. One gate batch: `x` is decomposed (for every level `t`, `x >> t b` and the one-hot of `(x >> (t - 1) b) mod 2^b`
//!    by interval outputs of one DCF per level on the same opened `x + r`), and a fresh uniform leaf `ell'_t` per
//!    tree is drawn (a shared uniform word reduced modulo `2^l_t` by a [`crate::mpc::Out::Mod`] gate).
//! 2. The scan RAM reads the record of `x >> T b`; an inner product with the one-hot gives the leaf of the last tree's
//!    block, and an add writes `ell'` into that entry.
//! 3. For each tree from the last to tree `0`: the block's leaf is **opened** (it is uniform and fresh: the block was
//!    given it at its previous access and nothing about it was revealed since); the path and the stash are compared
//!    with the target id by DPF **equality gates**; the block's words are the inner products of the hit bits with
//!    the slots, and the slots are cleared by multiplying with the hit bits. For a position-map tree the entry for
//!    the next tree is the inner product of the hit bits with the slots' one-hot-selected entries (computed in the
//!    gates' reshare round), so each tree costs four rounds on the critical path.
//! 4. Each block is written back to its tree's stash (first empty slot by prefix products) with its new leaf, the
//!    position-map entry updated by a multiplication with the one-hot, and the record changed by the operation.
//! 5. Two Circuit ORAM evictions per tree, all trees in lockstep, along the next two paths in reverse-lexicographic
//!    order (deterministic, public).
//! 6. A failure word (blocks that found no stash slot, blocks not found, blocks an eviction had nowhere to place) is
//!    opened; nonzero aborts the access with [`TreeError::Overflow`] or [`TreeError::Corrupt`]. It is zero unless the
//!    access fails; an aborted access reveals which check failed (and for the stash check, which tree). Before step 3 changes anything, a stash-full bit per tree (an equality
//!    gate in step 1's batch, opened with the first leaf) aborts an access that starts with a full stash, so a block is
//!    never removed from its path without a stash slot to return to; the insertion check of the failure word is then
//!    a consistency check.
//!
//! ## Eviction (one path, all as rounds of products; `H = l + 1` levels plus the stash as level 0)
//! - A DCF gate per slot (stash and path) on its leaf gives the thermometer `T_s[k] = [leaf in subtree of the path's
//!   level-k bucket]`, `k = 1..H` (an empty slot's sentinel leaf is in none). Its depth on the path is `sum_k T_s[k]`.
//! - Per level, `M_i = OR_s T_s` (the deepest block's thermometer), and the deepest slot of the level is the first
//!   `s` with `T_s = M_i` (an inner product with the one-hot of `max`, then a first-one prefix).
//! - `PrepareDeepest` as prefix computations: `goal_i` is the prefix OR of the `M` thermometers; level `j` is a new
//!   record `u_j = [maxdep_j > goal_{j-1}]` (an inner product); `src_i` (one-hot over levels) is the first level
//!   attaining `goal_i`, `u_j [maxdep_j >= goal_i]`; `deepest[i] = [goal_{i-1} >= i] src_{i-1}`.
//! - `PrepareTarget` from the leaf up, one round per level with one-hot `src`/`dest` vectors: every update of the
//!   original loop is a degree-2 polynomial of the state and precomputed vectors, because `src` and `dest` are one-hot
//!   or zero together (`e = src[i]`, `sv = sum src`: `src' = src - e e_i + e deepest[i] + (1 - sv) hasEmpty_i
//!   deepest[i]`, `target[i] = e dest`, `dest' = dest - target[i] + (e [deepest_i] + (1 - sv) hasEmpty_i [deepest_i])
//!   e_i`).
//! - `EvictOnceFast` without the sequential hold: the block taken from level `s` (its deepest, if `target[s]` is set)
//!   lands at level `i` iff `target[s] = i`, so the block written at `i` is `sum_s target[s][i] pick_s` (one inner
//!   product per word), placed in the first empty slot after the removal.
//!
//! ## Obliviousness
//! The opened values are the accessed blocks' leaves (uniform and independent of the index), the gates' masked
//! inputs (uniform), and the failure word; the eviction paths are public counters. The number and shape of gates,
//! products and rounds are fixed by the parameters: [`TreeCluster::access_log`] records each party's work per
//! access and `tests/tree_ram.rs` asserts it does not depend on the index, the data or the operation.
//!
//! ## Stash bound
//! Theorem 2 of the Circuit ORAM paper (deterministic eviction order, two evictions per access, `Z >= 4`):
//! `Pr[stash > R after an access] <= 14 e^-R`. The stash holds one more block between the read and the evictions,
//! so `S = R + 1` slots; the default `Z = 4`, `S = 32` fails with probability at most `14 e^-31 < 2^-40` per access
//! and tree (the theorem is stated for a tree of `N` buckets, as here). `Z = 2` is supported but has only the
//! paper's empirical bound. The failure event, a stash of `S` blocks after an access, makes the next access abort
//! before it changes the state (step 6); no block is lost.
//!
//! ## Security model
//! Semi-honest, one corrupt custodian of three (see [`crate::mpc`]); every key is dealt by a custodian, the scan
//! RAM's DPF pairs are generated by the custodians ([`crate::dkg`]), and no external dealer is used. A malicious
//! custodian can make results wrong undetected (unauthenticated shares and keys) but learns nothing more from
//! openings than a semi-honest one, since every opened value is masked or a fresh leaf.

use crate::dkg;
use crate::mpc::{cst, delay_mesh, DelayChan, open, prefix_product, product_reduce, Gates, MpcStats, Out, Part, Round, Spec};
use crate::rss::{local_own_seed, local_pair_seeds, PartyCtx, RssVec, RssWord};
use crate::scan::{AccessKind, DpfRam, RamError, RssMem, ScanConfig};
use crate::{CostReport, RamBackend};
use dark_nonlin::dpf_dkg3::{mem_mesh, Chan3, MemChan};
use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;

/// Slot fields.
pub const F_VALID: usize = 0;
pub const F_ID: usize = 1;
pub const F_LEAF: usize = 2;
pub const F_DATA: usize = 3;

/// Parameters of a tree RAM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TreeParams {
    pub n_bits: usize,
    pub w: usize,
    /// Bucket size.
    pub z: usize,
    /// Stash slots.
    pub stash: usize,
    /// Position-map entries per block are `2^pack_bits`.
    pub pack_bits: usize,
    /// The position map is a scan RAM once it has at most `2^base_bits` records.
    pub base_bits: usize,
}

impl TreeParams {
    /// `Z = 4`, `S = 32` (the proven regime, see the module docs), 16 leaves per position-map block, scan RAM below
    /// `2^12` records.
    pub fn new(n_bits: usize, w: usize) -> Self {
        Self { n_bits, w, z: 4, stash: 32, pack_bits: 4, base_bits: 12 }
    }
}

/// Shape of one tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TreeShape {
    /// `2^n_bits` blocks.
    pub n_bits: usize,
    /// `2^l` leaves, `l + 1` levels of buckets.
    pub l: usize,
    pub w: usize,
}

impl TreeShape {
    pub fn f(&self) -> usize {
        self.w + F_DATA
    }
    pub fn h(&self) -> usize {
        self.l + 1
    }
    pub fn buckets(&self) -> usize {
        (1usize << (self.l + 1)) - 1
    }
}

/// Recursion of a tree RAM.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub p: TreeParams,
    pub trees: Vec<TreeShape>,
    /// The scan RAM has `2^base_bits` records of `2^pack_bits` words.
    pub base_bits: usize,
}

impl Layout {
    pub fn new(p: TreeParams) -> Self {
        let b = p.pack_bits;
        assert!(b >= 1 && b <= 8, "pack_bits {b}");
        assert!(p.z >= 1 && p.stash >= 1);
        assert!(p.n_bits >= b + 3, "n_bits {} needs at least pack_bits + 3", p.n_bits);
        assert!(p.n_bits < crate::dpf::MAX_DOMAIN_BITS, "n_bits {}: block ids need an equality domain of n_bits + 1 <= {} bits", p.n_bits, crate::dpf::MAX_DOMAIN_BITS);
        let mut trees = Vec::new();
        loop {
            let nt = p.n_bits - trees.len() * b;
            assert!(nt >= 2);
            trees.push(TreeShape { n_bits: nt, l: nt - 1, w: if trees.is_empty() { p.w } else { 1 << b } });
            // Stop when this tree's position map fits the scan RAM, or when one more tree would leave a scan RAM
            // below the DPF's minimum domain of 2^3 records (this tree's map is then the scan RAM, of nt - b >= 3 bits).
            if nt - b <= p.base_bits.max(3) || nt < 2 * b + 3 {
                break;
            }
        }
        let base_bits = trees.last().unwrap().n_bits - b;
        assert!((3..=crate::dpf::MAX_DOMAIN_BITS).contains(&base_bits), "scan RAM of 2^{base_bits} records is outside the DPF's domains");
        Self { p, trees, base_bits }
    }
    pub fn pk(&self) -> usize {
        1 << self.p.pack_bits
    }

    /// Exact protocol counts of one access, from the protocol description (summed over the three parties where a
    /// quantity is per party): `tests/tree_ram.rs` checks the measured counters against them.
    pub fn ideal(&self) -> Ideal {
        let (z, s, pk) = (self.p.z, self.p.stash, self.pk() as u64);
        let tn = self.trees.len() as u64;
        let slots: Vec<u64> = self.trees.iter().map(|sh| (s + sh.h() * z) as u64).collect();
        let sum_slots: u64 = slots.iter().sum();
        let hmax = self.trees.iter().map(|sh| sh.h()).max().unwrap();
        // Gates: decomposition, per tree a leaf reduction and a stash-full test, one equality per path/stash slot,
        // one DCF per slot and eviction (two evictions).
        let gates = 1 + 2 * tn + 3 * sum_slots;
        let eq_parts = sum_slots + tn;
        let dcf_parts = 2 * tn + 2 * sum_slots;
        // Two evaluators per gate; a DCF part evaluates p and two points per interval.
        let dec_points = tn * (1 + 2 * pk);
        let evict_points: u64 = self.trees.iter().zip(&slots).map(|(sh, n)| n * (1 + 2 * sh.h() as u64)).sum();
        let dcf_evals = 2 * (dec_points + tn + 2 * evict_points);
        let dpf_evals = 2 * eq_parts;
        let lg = |n: usize| -> u64 { (usize::BITS - n.saturating_sub(1).leading_zeros()) as u64 };
        let evict_rounds = 2 + lg(s.max(z)) + 1 + lg(s.max(z).max(hmax + 1)) + 5 + (hmax as u64 + 1) + 2 + lg(z) + 2;
        let online_rounds = 2 // decomposition and leaves
            + 4 // scan RAM read (2), entry selection (1), add (1)
            + 4 * tn // per tree: open leaf, gates, reshare, take block
            + (tn >= 2) as u64 // position-map entry updates
            + lg(s) + 1 // stash insertion
            + 2 * evict_rounds
            + 1; // failure word
        Ideal { gates, eq_parts, dcf_parts, dpf_evals, dcf_evals, online_rounds }
    }
}

/// Exact counts of one access ([`Layout::ideal`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ideal {
    pub gates: u64,
    pub eq_parts: u64,
    pub dcf_parts: u64,
    /// Over all evaluators.
    pub dpf_evals: u64,
    pub dcf_evals: u64,
    /// Rounds after preprocessing (the scan RAM's DPF generation is not counted).
    pub online_rounds: u64,
}

/// Why an access failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeError {
    Ram(RamError),
    /// A block had no slot (stash full at insertion, or no empty slot at an eviction destination); aborted visibly.
    Overflow(&'static str),
    /// The shared state is inconsistent (a block was not found, or an opened leaf is out of range).
    Corrupt(&'static str),
}

impl From<RamError> for TreeError {
    fn from(e: RamError) -> Self {
        TreeError::Ram(e)
    }
}

impl From<TreeError> for RamError {
    fn from(e: TreeError) -> Self {
        match e {
            TreeError::Ram(r) => r,
            // RamError has no capacity or corruption variant yet; an abort must stay visible, so it panics.
            TreeError::Overflow(m) => panic!("tree RAM aborted: {m}"),
            TreeError::Corrupt(m) => panic!("tree RAM state corrupt: {m}"),
        }
    }
}

/// One party's share of one tree.
#[derive(Clone, Debug)]
pub struct TreeShare {
    pub shape: TreeShape,
    pub z: usize,
    pub s: usize,
    /// Buckets in heap order (root `0`, children `2 i + 1`, `2 i + 2`), slot-major then field: `X_{me+1}` and
    /// `X_{me+2}`.
    pub a: Vec<u64>,
    pub b: Vec<u64>,
    /// Stash, slot-major.
    pub sa: Vec<u64>,
    pub sb: Vec<u64>,
    /// Evictions done (selects the next eviction path).
    pub evictions: u64,
}

impl TreeShare {
    fn zeros(shape: TreeShape, z: usize, s: usize) -> Self {
        let f = shape.f();
        Self { shape, z, s, a: vec![0; shape.buckets() * z * f], b: vec![0; shape.buckets() * z * f], sa: vec![0; s * f], sb: vec![0; s * f], evictions: 0 }
    }

    /// Bucket at `depth` on the path to `leaf`.
    pub fn bucket(&self, leaf: u64, depth: usize) -> usize {
        (1usize << depth) - 1 + (leaf >> (self.shape.l - depth)) as usize
    }

    pub fn n_slots(&self) -> usize {
        self.s + self.shape.h() * self.z
    }

    /// Stash slots, then the path's buckets from the root to the leaf (`n_slots * f` words).
    fn gather(&self, leaf: u64) -> Vec<RssWord> {
        let f = self.shape.f();
        let mut v = Vec::with_capacity(self.n_slots() * f);
        v.extend(self.sa.iter().zip(&self.sb).map(|(&a, &b)| RssWord { a, b }));
        for d in 0..self.shape.h() {
            let o = self.bucket(leaf, d) * self.z * f;
            v.extend(self.a[o..o + self.z * f].iter().zip(&self.b[o..o + self.z * f]).map(|(&a, &b)| RssWord { a, b }));
        }
        v
    }

    fn scatter(&mut self, leaf: u64, v: &[RssWord]) {
        let f = self.shape.f();
        let sf = self.s * f;
        for (i, w) in v[..sf].iter().enumerate() {
            self.sa[i] = w.a;
            self.sb[i] = w.b;
        }
        for d in 0..self.shape.h() {
            let o = self.bucket(leaf, d) * self.z * f;
            let src = &v[sf + d * self.z * f..sf + (d + 1) * self.z * f];
            for (i, w) in src.iter().enumerate() {
                self.a[o + i] = w.a;
                self.b[o + i] = w.b;
            }
        }
    }
}

/// Eviction path number `c`: reverse-lexicographic order over `2^l` leaves.
pub fn eviction_leaf(c: u64, l: usize) -> u64 {
    if l == 0 {
        0
    } else {
        (c & ((1u64 << l) - 1)).reverse_bits() >> (64 - l)
    }
}

/// Input-independent preprocessing a party did: the scan RAM's DPF generation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PrepStats {
    pub rounds: u64,
    pub bytes: u64,
}

/// One party's work in one access.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AccessWork {
    pub rounds: u64,
    pub sent_bytes: u64,
    pub sent_msgs: u64,
    pub mpc: MpcStats,
    pub prep: PrepStats,
}

/// The operation of an access.
#[derive(Clone, Debug)]
pub enum Op {
    Read,
    Add(RssVec),
    Write(RssVec),
}

/// One party.
pub struct TreeParty {
    pub ctx: PartyCtx,
    pub gates: Gates,
    pub trees: Vec<TreeShare>,
    /// The last tree's position map (backend (a)).
    pub base: DpfRam,
    pub prep: PrepStats,
}

/// Per-eviction job state.
struct Ev {
    t: usize,
    leaf: u64,
    h: usize,
    z: usize,
    s: usize,
    f: usize,
    sl: Vec<RssWord>,
}

impl Ev {
    fn n_slots(&self) -> usize {
        self.s + self.h * self.z
    }
    /// Slots of level `i` (level 0 is the stash).
    fn level(&self, i: usize) -> std::ops::Range<usize> {
        if i == 0 {
            0..self.s
        } else {
            self.s + (i - 1) * self.z..self.s + i * self.z
        }
    }
}

impl TreeParty {
    fn new(lay: &Layout, me: usize, seed: u64) -> Self {
        let seeds = local_pair_seeds(seed);
        let trees = lay.trees.iter().map(|&sh| TreeShare::zeros(sh, lay.p.z, lay.p.stash)).collect();
        Self {
            ctx: PartyCtx::new(me, seeds[me], local_own_seed(seed, me)),
            gates: Gates::new(),
            trees,
            base: DpfRam::new(RssMem::zeros(me, lay.base_bits, lay.pk()), ScanConfig { sub_depth: 9, threads: 1 }),
            prep: PrepStats::default(),
        }
    }

    /// One oblivious access; returns the record's value before the operation.
    pub fn access(&mut self, chan: &mut impl Chan3, lay: &Layout, x: RssWord, op: &Op) -> Result<RssVec, TreeError> {
        let me = self.ctx.me;
        let one = cst(me, 1);
        let tn = lay.trees.len();
        let b = lay.p.pack_bits;
        let pk = lay.pk();
        let w0 = lay.p.w;

        // Preprocessing: the scan RAM's two DPF pairs (read, then add), generated by the custodians.
        let (r0, b0) = (self.ctx.stats.rounds, self.ctx.stats.sent_bytes);
        let t0 = self.base.t;
        let g = self.base.g.clone();
        let prep_r = dkg::access_preps(&mut self.ctx, chan, &g, t0, 1, lay.base_bits, pk, AccessKind::Read)?.pop().unwrap();
        let prep_m = dkg::access_preps(&mut self.ctx, chan, &g, t0 + 1, 1, lay.base_bits, pk, AccessKind::Modify)?.pop().unwrap();
        self.prep.rounds += self.ctx.stats.rounds - r0;
        self.prep.bytes += self.ctx.stats.sent_bytes - b0;

        // 1. Decomposition of x and fresh leaves (one gate batch).
        let dec = Spec {
            parts: (1..=tn)
                .map(|t| Part::Dcf {
                    bits: t * b,
                    outs: (0..pk as u64).map(|j| Out::In(j << ((t - 1) * b), (j + 1) << ((t - 1) * b))).chain([Out::Shr]).collect(),
                })
                .collect(),
        };
        let leaf_specs: Vec<Spec> = lay.trees.iter().map(|sh| Spec::modulo(sh.l)).collect();
        let rnd = self.gates.random(&self.ctx, tn);
        // [stash full] per tree: an equality gate on (S - number of valid stash slots).
        let s_cap = lay.p.stash;
        let full_spec = Spec::eq((usize::BITS - s_cap.leading_zeros()) as usize + 1);
        let stash_count: Vec<RssWord> = self.trees.iter().map(|tr| (0..tr.s).fold(cst(me, 0), |acc, k| acc + RssWord { a: tr.sa[k * tr.shape.f() + F_VALID], b: tr.sb[k * tr.shape.f() + F_VALID] })).collect();
        let mut items: Vec<(RssWord, &Spec)> = vec![(x, &dec)];
        items.extend((0..tn).map(|t| (rnd[t], &leaf_specs[t])));
        items.extend((0..tn).map(|t| (cst(me, s_cap as u64) - stash_count[t], &full_spec)));
        let out = self.gates.eval_now(&mut self.ctx, chan, &items)?;
        // oh[t] (t = 1..=tn) and id[t].
        let mut oh: Vec<Vec<RssWord>> = vec![Vec::new()];
        let mut id: Vec<RssWord> = vec![x];
        for t in 1..=tn {
            let o = &out[0][(t - 1) * (pk + 1)..t * (pk + 1)];
            oh.push(o[..pk].to_vec());
            id.push(o[pk]);
        }
        let newleaf: Vec<RssWord> = (0..tn).map(|t| out[1 + t][0]).collect();
        let stash_full: Vec<RssWord> = (0..tn).map(|t| out[1 + tn + t][0]).collect();

        // 2. The scan RAM: read the record, take the entry; the new leaf is written once the stash check passed.
        let rec = self.base.read_batch(&mut self.ctx, chan, &[id[tn]], std::slice::from_ref(&prep_r))?.pop().unwrap();
        let mut r = Round::new();
        let hl = r.ip((0..pk).map(|j| (oh[tn][j], rec.word(j))));
        let hd: Vec<usize> = (0..pk).map(|j| r.mul(oh[tn][j], newleaf[tn - 1] - rec.word(j))).collect();
        let o = r.run(&mut self.ctx, chan, &mut self.gates.stats)?;
        let mut leaf_cur = o[hl];
        let mut delta = Some(RssVec { a: hd.iter().map(|&k| o[k].a).collect(), b: hd.iter().map(|&k| o[k].b).collect() });

        // 3. Read and remove the block in every tree, last tree first.
        let mut data: Vec<Vec<RssWord>> = vec![Vec::new(); tn];
        let mut fail_missing = cst(me, 0);
        for t in (0..tn).rev() {
            let sh = lay.trees[t];
            let f = sh.f();
            let lv = if t == tn - 1 {
                // The first opening also carries the stash-full bits (zero unless the previous access left a stash
                // of S blocks, the failure event of the stash bound): abort before anything is changed.
                let mut v = vec![leaf_cur];
                v.extend_from_slice(&stash_full);
                let o = open(&mut self.ctx, chan, &mut self.gates.stats, &v)?;
                if o[1..].iter().any(|&f| f != 0) {
                    return Err(TreeError::Overflow("stash full before the access"));
                }
                self.base.add_batch(&mut self.ctx, chan, &[id[tn]], &[delta.take().unwrap()], std::slice::from_ref(&prep_m))?;
                o[0]
            } else {
                open(&mut self.ctx, chan, &mut self.gates.stats, &[leaf_cur])?[0]
            };
            if lv >> sh.l != 0 {
                return Err(TreeError::Corrupt("opened leaf outside the tree"));
            }
            let tr = &self.trees[t];
            let ns = tr.n_slots();
            let mut sl = tr.gather(lv);
            let idf = id[t] * 2 + one;
            let spec = Spec::eq(sh.n_bits + 1);
            let items: Vec<(RssWord, &Spec)> = (0..ns).map(|s| (sl[s * f + F_ID] - idf, &spec)).collect();
            let mut round = Round::new();
            let gh = self.gates.eval(&mut self.ctx, chan, &items, &mut round)?;
            let wh: Vec<usize> = if t >= 1 { (0..ns).map(|s| round.ip((0..pk).map(|j| (oh[t][j], sl[s * f + F_DATA + j])))).collect() } else { Vec::new() };
            let o = round.run(&mut self.ctx, chan, &mut self.gates.stats)?;
            let hit: Vec<RssWord> = gh.iter().map(|&k| o[k]).collect();
            let ws: Vec<RssWord> = wh.iter().map(|&k| o[k]).collect();

            let mut r = Round::new();
            let dh: Vec<usize> = (0..sh.w).map(|j| r.ip((0..ns).map(|s| (hit[s], sl[s * f + F_DATA + j])))).collect();
            let fh = r.ip((0..ns).map(|s| (hit[s], sl[s * f + F_VALID])));
            let nh = (t >= 1).then(|| r.ip((0..ns).map(|s| (hit[s], ws[s]))));
            let rm: Vec<usize> = (0..ns * f).map(|k| r.mul(hit[k / f], sl[k])).collect();
            let o = r.run(&mut self.ctx, chan, &mut self.gates.stats)?;
            for k in 0..ns * f {
                sl[k] = sl[k] - o[rm[k]];
            }
            self.trees[t].scatter(lv, &sl);
            data[t] = dh.iter().map(|&k| o[k]).collect();
            fail_missing = fail_missing + one - o[fh];
            if let Some(nh) = nh {
                leaf_cur = o[nh];
            }
        }

        // 4. New contents: position-map entries get the next tree's new leaf; the record gets the operation.
        let mut r = Round::new();
        let upd: Vec<Vec<usize>> = (0..tn).map(|t| if t == 0 { Vec::new() } else { (0..pk).map(|j| r.mul(oh[t][j], newleaf[t - 1] - data[t][j])).collect() }).collect();
        let o = r.run(&mut self.ctx, chan, &mut self.gates.stats)?;
        let mut newdata: Vec<Vec<RssWord>> = Vec::with_capacity(tn);
        for t in 0..tn {
            if t == 0 {
                newdata.push(match op {
                    Op::Read => data[0].clone(),
                    Op::Add(d) => (0..w0).map(|j| data[0][j] + d.word(j)).collect(),
                    Op::Write(v) => (0..w0).map(|j| v.word(j)).collect(),
                });
            } else {
                newdata.push((0..pk).map(|j| data[t][j] + o[upd[t][j]]).collect());
            }
        }
        // Stash insertion: first empty slot from prefix products of the valid bits.
        let mut lists: Vec<Vec<RssWord>> = self.trees.iter().map(|tr| (0..tr.s).map(|s| RssWord { a: tr.sa[s * tr.shape.f() + F_VALID], b: tr.sb[s * tr.shape.f() + F_VALID] }).collect()).collect();
        prefix_product(&mut self.ctx, chan, &mut self.gates.stats, &mut lists)?;
        let mut fail_overflow = cst(me, 0);
        let mut r = Round::new();
        let mut place: Vec<Vec<usize>> = Vec::with_capacity(tn);
        for t in 0..tn {
            let sh = lay.trees[t];
            let f = sh.f();
            let s = self.trees[t].s;
            let mut blk = vec![one, id[t] * 2 + one, newleaf[t] - cst(me, 1u64 << sh.l)];
            blk.extend_from_slice(&newdata[t]);
            debug_assert_eq!(blk.len(), f);
            let p = &lists[t];
            let mut hs = Vec::with_capacity(s * f);
            for si in 0..s {
                let prev = if si == 0 { one } else { p[si - 1] };
                let fe = prev - p[si];
                for fi in 0..f {
                    hs.push(r.mul(fe, blk[fi]));
                }
            }
            place.push(hs);
            fail_overflow = fail_overflow + p[s - 1];
        }
        let o = r.run(&mut self.ctx, chan, &mut self.gates.stats)?;
        for t in 0..tn {
            let tr = &mut self.trees[t];
            for (k, &hk) in place[t].iter().enumerate() {
                tr.sa[k] = tr.sa[k].wrapping_add(o[hk].a);
                tr.sb[k] = tr.sb[k].wrapping_add(o[hk].b);
            }
        }

        // 5. Two evictions per tree, all trees in lockstep.
        let mut fail_evict = cst(me, 0);
        for _ in 0..2 {
            for l in self.evict_all(chan)? {
                fail_evict = fail_evict + l;
            }
        }

        // 6. Failure word.
        let fw = open(&mut self.ctx, chan, &mut self.gates.stats, &[fail_overflow, fail_missing, fail_evict])?;
        if fw[0] != 0 {
            return Err(TreeError::Overflow("stash full at insertion"));
        }
        if fw[2] != 0 {
            return Err(TreeError::Overflow("eviction destination without an empty slot"));
        }
        if fw[1] != 0 {
            return Err(TreeError::Corrupt("accessed block not found on its path"));
        }
        Ok(RssVec { a: data[0].iter().map(|w| w.a).collect(), b: data[0].iter().map(|w| w.b).collect() })
    }

    /// One Circuit ORAM eviction in every tree (lockstep); returns each tree's shared count of blocks that found no
    /// slot (zero unless the invariant is broken).
    fn evict_all(&mut self, chan: &mut impl Chan3) -> Result<Vec<RssWord>, RamError> {
        let me = self.ctx.me;
        let one = cst(me, 1);
        let zero = cst(me, 0);
        let mut jobs: Vec<Ev> = self
            .trees
            .iter_mut()
            .enumerate()
            .map(|(t, tr)| {
                let leaf = eviction_leaf(tr.evictions, tr.shape.l);
                tr.evictions += 1;
                Ev { t, leaf, h: tr.shape.h(), z: tr.z, s: tr.s, f: tr.shape.f(), sl: tr.gather(leaf) }
            })
            .collect();
        let ctx = &mut self.ctx;
        let gates = &mut self.gates;

        // E1: thermometers T[job][slot][k-1], k = 1..=H.
        let specs: Vec<Spec> = jobs
            .iter()
            .map(|j| {
                let l = j.h - 1;
                let iv: Vec<(u64, u64)> = (0..j.h)
                    .map(|d| {
                        let sh = l - d;
                        let lo = (j.leaf >> sh) << sh;
                        (lo, lo + (1u64 << sh))
                    })
                    .collect();
                Spec::intervals(l + 1, &iv)
            })
            .collect();
        let mut items: Vec<(RssWord, &Spec)> = Vec::new();
        for (ji, j) in jobs.iter().enumerate() {
            let l = j.h - 1;
            for s in 0..j.n_slots() {
                items.push((j.sl[s * j.f + F_LEAF] + cst(me, 1u64 << l), &specs[ji]));
            }
        }
        let th: Vec<Vec<RssWord>> = gates.eval_now(ctx, chan, &items)?;
        let mut therm: Vec<Vec<Vec<RssWord>>> = Vec::with_capacity(jobs.len());
        let mut it = th.into_iter();
        for j in &jobs {
            therm.push((0..j.n_slots()).map(|_| it.next().unwrap()).collect());
        }

        // E2: M[job][level][k-1] = OR over the level's slots; full[job][level] = AND of valid bits (levels >= 1).
        let mut lists = Vec::new();
        for (ji, j) in jobs.iter().enumerate() {
            for i in 0..=j.h {
                for k in 0..j.h {
                    lists.push(j.level(i).map(|s| one - therm[ji][s][k]).collect());
                }
            }
            for i in 1..=j.h {
                lists.push(j.level(i).map(|s| j.sl[s * j.f + F_VALID]).collect());
            }
        }
        let red = product_reduce(ctx, chan, &mut gates.stats, lists)?;
        let mut it = red.into_iter();
        let mut mx: Vec<Vec<Vec<RssWord>>> = Vec::new();
        let mut has_empty: Vec<Vec<RssWord>> = Vec::new();
        for j in &jobs {
            mx.push((0..=j.h).map(|_| (0..j.h).map(|_| one - it.next().unwrap()).collect()).collect());
            let mut he = vec![zero];
            he.extend((1..=j.h).map(|_| one - it.next().unwrap()));
            has_empty.push(he);
        }
        // M_i[k] for k = 1..=H is mx[i][k-1]; M_i[H+1] = 0.
        let m_at = |mx: &Vec<Vec<RssWord>>, i: usize, k: usize, h: usize| -> RssWord {
            if k == 0 {
                one
            } else if k > h {
                zero
            } else {
                mx[i][k - 1]
            }
        };

        // E3: x_s = [depth of slot s = depth of its level's deepest block] = <one-hot(max), T_s>.
        let mut r = Round::new();
        let mut xh: Vec<Vec<usize>> = Vec::new();
        for (ji, j) in jobs.iter().enumerate() {
            let mut v = Vec::with_capacity(j.n_slots());
            for i in 0..=j.h {
                for s in j.level(i) {
                    v.push(r.ip((1..=j.h).map(|k| (m_at(&mx[ji], i, k, j.h) - m_at(&mx[ji], i, k + 1, j.h), therm[ji][s][k - 1]))));
                }
            }
            xh.push(v);
        }
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let xs: Vec<Vec<RssWord>> = xh.iter().map(|v| v.iter().map(|&k| o[k]).collect()).collect();

        // E4/E5: first deepest slot per level (prefix products of 1 - x) and goal thermometers (prefix products of
        // 1 - M over levels), in the same rounds.
        let mut lists: Vec<Vec<RssWord>> = Vec::new();
        for (ji, j) in jobs.iter().enumerate() {
            for i in 0..=j.h {
                lists.push(j.level(i).map(|s| one - xs[ji][s]).collect());
            }
            for k in 1..=j.h {
                lists.push((0..=j.h).map(|i| one - mx[ji][i][k - 1]).collect());
            }
        }
        prefix_product(ctx, chan, &mut gates.stats, &mut lists)?;
        let mut it = lists.into_iter();
        let mut dsel: Vec<Vec<RssWord>> = Vec::new();
        // gamma[job][i][k] for k = 0..=H+1 (gamma[.][0] = 1, gamma[.][H+1] = 0).
        let mut gamma: Vec<Vec<Vec<RssWord>>> = Vec::new();
        for j in &jobs {
            let mut ds = Vec::with_capacity(j.n_slots());
            for _ in 0..=j.h {
                let q = it.next().unwrap();
                for (si, qs) in q.iter().enumerate() {
                    let prev = if si == 0 { one } else { q[si - 1] };
                    ds.push(prev - *qs);
                }
            }
            dsel.push(ds);
            let rk: Vec<Vec<RssWord>> = (1..=j.h).map(|_| it.next().unwrap()).collect();
            gamma.push(
                (0..=j.h)
                    .map(|i| {
                        let mut g = vec![one];
                        g.extend((1..=j.h).map(|k| one - rk[k - 1][i]));
                        g.push(zero);
                        g
                    })
                    .collect(),
            );
        }
        // One-hot of goal_i over g = 0..=H.
        let og = |gamma: &Vec<Vec<RssWord>>, i: usize, g: usize| -> RssWord { gamma[i][g] - gamma[i][g + 1] };

        // E5b: u_i = [maxdep_i > goal_{i-1}] (u_0 = M_0[1]).
        let mut r = Round::new();
        let mut uh: Vec<Vec<usize>> = Vec::new();
        for (ji, j) in jobs.iter().enumerate() {
            uh.push((1..=j.h).map(|i| r.ip((0..j.h).map(|g| (og(&gamma[ji], i - 1, g), m_at(&mx[ji], i, g + 1, j.h))))).collect());
        }
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let u: Vec<Vec<RssWord>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, _)| {
                let mut v = vec![m_at(&mx[ji], 0, 1, jobs[ji].h)];
                v.extend(uh[ji].iter().map(|&k| o[k]));
                v
            })
            .collect();

        // E6: uM_j[g] = u_j M_j[g] (g = 1..=H; uM_j[0] = u_j).
        let mut r = Round::new();
        let umh: Vec<Vec<Vec<usize>>> = jobs.iter().enumerate().map(|(ji, j)| (0..=j.h).map(|lv| (1..=j.h).map(|g| r.mul(u[ji][lv], mx[ji][lv][g - 1])).collect()).collect()).collect();
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let um: Vec<Vec<Vec<RssWord>>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, j)| {
                (0..=j.h)
                    .map(|lv| {
                        let mut v = vec![u[ji][lv]];
                        v.extend(umh[ji][lv].iter().map(|&k| o[k]));
                        v
                    })
                    .collect()
            })
            .collect();

        // E7: src_i[j] = u_j [maxdep_j >= goal_i] for i < H, j <= i.
        let mut r = Round::new();
        let sh_: Vec<Vec<Vec<usize>>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, jb)| (0..jb.h).map(|i| (0..=i).map(|j| r.ip((0..=jb.h).map(|g| (og(&gamma[ji], i, g), um[ji][j][g])))).collect()).collect())
            .collect();
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let src: Vec<Vec<Vec<RssWord>>> = sh_.iter().map(|v| v.iter().map(|w| w.iter().map(|&k| o[k]).collect()).collect()).collect();

        // E8: deepest[i][j] = [goal_{i-1} >= i] src_{i-1}[j] (i = 1..=H, j < i); dpv_i = [goal_{i-1} >= i].
        let mut r = Round::new();
        let dh: Vec<Vec<Vec<usize>>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, jb)| (1..=jb.h).map(|i| (0..i).map(|j| r.mul(gamma[ji][i - 1][i], src[ji][i - 1][j])).collect()).collect())
            .collect();
        let o = r.run(ctx, chan, &mut gates.stats)?;
        // deep[job][i] is a vector over levels 0..=H (zero at j >= i); index 0 unused (stash is never a destination).
        let deep: Vec<Vec<Vec<RssWord>>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, jb)| {
                let mut v = vec![vec![zero; jb.h + 1]];
                for i in 1..=jb.h {
                    let mut row = vec![zero; jb.h + 1];
                    for j in 0..i {
                        row[j] = o[dh[ji][i - 1][j]];
                    }
                    v.push(row);
                }
                v
            })
            .collect();
        let dpv: Vec<Vec<RssWord>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, jb)| {
                let mut v = vec![zero];
                v.extend((1..=jb.h).map(|i| gamma[ji][i - 1][i]));
                v
            })
            .collect();

        // E9: Y_i = hasEmpty_i deepest[i], hEdpv_i = hasEmpty_i dpv_i.
        let mut r = Round::new();
        let yh: Vec<Vec<(Vec<usize>, usize)>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, jb)| (1..=jb.h).map(|i| ((0..i).map(|j| r.mul(has_empty[ji][i], deep[ji][i][j])).collect(), r.mul(has_empty[ji][i], dpv[ji][i]))).collect())
            .collect();
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let mut yv: Vec<Vec<Vec<RssWord>>> = Vec::new();
        let mut hedpv: Vec<Vec<RssWord>> = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            let mut yy = vec![vec![zero; jb.h + 1]];
            let mut hh = vec![zero];
            for i in 1..=jb.h {
                let mut row = vec![zero; jb.h + 1];
                for j in 0..i {
                    row[j] = o[yh[ji][i - 1].0[j]];
                }
                yy.push(row);
                hh.push(o[yh[ji][i - 1].1]);
            }
            yv.push(yy);
            hedpv.push(hh);
        }

        // E10: PrepareTarget, from the leaf level up to the stash, one round per level (all jobs in lockstep).
        let hmax = jobs.iter().map(|j| j.h).max().unwrap();
        let mut sigma: Vec<Vec<RssWord>> = jobs.iter().map(|j| vec![zero; j.h + 1]).collect();
        let mut delta: Vec<Vec<RssWord>> = jobs.iter().map(|j| vec![zero; j.h + 1]).collect();
        let mut target: Vec<Vec<Vec<RssWord>>> = jobs.iter().map(|j| vec![vec![zero; j.h + 1]; j.h + 1]).collect();
        for step in 0..=hmax {
            let mut r = Round::new();
            let mut hs: Vec<Option<(usize, Vec<usize>, Vec<usize>, Vec<usize>, usize, usize)>> = Vec::new();
            for (ji, jb) in jobs.iter().enumerate() {
                if step > jb.h {
                    hs.push(None);
                    continue;
                }
                let i = jb.h - step;
                let e = sigma[ji][i];
                let sv = sigma[ji].iter().fold(zero, |a, x| a + *x);
                let nsv = one - sv;
                let tg: Vec<usize> = (0..=jb.h).map(|j| r.mul(e, delta[ji][j])).collect();
                let ex: Vec<usize> = (0..i).map(|j| r.mul(e, deep[ji][i][j])).collect();
                let oy: Vec<usize> = (0..i).map(|j| r.mul(nsv, yv[ji][i][j])).collect();
                let c1 = r.mul(e, dpv[ji][i]);
                let c2 = r.mul(nsv, hedpv[ji][i]);
                hs.push(Some((i, tg, ex, oy, c1, c2)));
            }
            let o = r.run(ctx, chan, &mut gates.stats)?;
            for (ji, h) in hs.into_iter().enumerate() {
                let Some((i, tg, ex, oy, c1, c2)) = h else { continue };
                let e = sigma[ji][i];
                for j in 0..=jobs[ji].h {
                    target[ji][i][j] = o[tg[j]];
                    delta[ji][j] = delta[ji][j] - o[tg[j]];
                }
                sigma[ji][i] = sigma[ji][i] - e;
                for j in 0..i {
                    sigma[ji][j] = sigma[ji][j] + o[ex[j]] + o[oy[j]];
                }
                delta[ji][i] = delta[ji][i] + o[c1] + o[c2];
            }
        }

        // E11: d'_s = [target of its level is set] dsel_s.
        let mut r = Round::new();
        let ddh: Vec<Vec<usize>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, jb)| {
                let mut v = Vec::with_capacity(jb.n_slots());
                for i in 0..=jb.h {
                    let tv = target[ji][i].iter().fold(zero, |a, x| a + *x);
                    for s in jb.level(i) {
                        v.push(r.mul(tv, dsel[ji][s]));
                    }
                }
                v
            })
            .collect();
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let dd: Vec<Vec<RssWord>> = ddh.iter().map(|v| v.iter().map(|&k| o[k]).collect()).collect();

        // E12: take the deepest block of every level whose target is set.
        let mut r = Round::new();
        let mut pk_h: Vec<Vec<Vec<usize>>> = Vec::new();
        let mut rm_h: Vec<Vec<usize>> = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            pk_h.push((0..=jb.h).map(|i| (0..jb.f).map(|fi| r.ip(jb.level(i).map(|s| (dd[ji][s], jb.sl[s * jb.f + fi])))).collect()).collect());
            rm_h.push((0..jb.n_slots() * jb.f).map(|k| r.mul(dd[ji][k / jb.f], jb.sl[k])).collect());
        }
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let pick: Vec<Vec<Vec<RssWord>>> = pk_h.iter().map(|v| v.iter().map(|w| w.iter().map(|&k| o[k]).collect()).collect()).collect();
        for (ji, jb) in jobs.iter_mut().enumerate() {
            for k in 0..jb.sl.len() {
                jb.sl[k] = jb.sl[k] - o[rm_h[ji][k]];
            }
        }
        // First empty slot of every bucket after the removal.
        let mut lists: Vec<Vec<RssWord>> = Vec::new();
        for jb in &jobs {
            for i in 1..=jb.h {
                lists.push(jb.level(i).map(|s| jb.sl[s * jb.f + F_VALID]).collect());
            }
        }
        prefix_product(ctx, chan, &mut gates.stats, &mut lists)?;
        let mut it = lists.into_iter();
        let mut fe: Vec<Vec<RssWord>> = Vec::new();
        let mut full: Vec<Vec<RssWord>> = Vec::new();
        for jb in &jobs {
            let mut f = vec![zero; jb.n_slots()];
            let mut fl = vec![zero];
            for i in 1..=jb.h {
                let p = it.next().unwrap();
                for (k, s) in jb.level(i).enumerate() {
                    let prev = if k == 0 { one } else { p[k - 1] };
                    f[s] = prev - p[k];
                }
                fl.push(*p.last().unwrap());
            }
            fe.push(f);
            full.push(fl);
        }

        // E13: the block landing at level i is the one taken from the level s with target[s] = i.
        let mut r = Round::new();
        let tw_h: Vec<Vec<Vec<usize>>> = jobs
            .iter()
            .enumerate()
            .map(|(ji, jb)| (1..=jb.h).map(|i| (0..jb.f).map(|fi| r.ip((0..i).map(|s| (target[ji][s][i], pick[ji][s][fi])))).collect()).collect())
            .collect();
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let towrite: Vec<Vec<Vec<RssWord>>> = tw_h.iter().map(|v| v.iter().map(|w| w.iter().map(|&k| o[k]).collect()).collect()).collect();

        // E14: place it in the first empty slot; count blocks with no empty slot.
        let mut r = Round::new();
        let mut pl_h: Vec<Vec<(usize, usize)>> = Vec::new();
        let mut lost_h: Vec<usize> = Vec::new();
        for (ji, jb) in jobs.iter().enumerate() {
            let mut v = Vec::new();
            for i in 1..=jb.h {
                for s in jb.level(i) {
                    for fi in 0..jb.f {
                        v.push((s * jb.f + fi, r.mul(fe[ji][s], towrite[ji][i - 1][fi])));
                    }
                }
            }
            pl_h.push(v);
            lost_h.push(r.ip((1..=jb.h).map(|i| (towrite[ji][i - 1][F_VALID], full[ji][i]))));
        }
        let o = r.run(ctx, chan, &mut gates.stats)?;
        let mut lost = Vec::with_capacity(jobs.len());
        for (ji, jb) in jobs.iter_mut().enumerate() {
            for &(k, h) in &pl_h[ji] {
                jb.sl[k] = jb.sl[k] + o[h];
            }
            lost.push(o[lost_h[ji]]);
        }
        for jb in jobs {
            self.trees[jb.t].scatter(jb.leaf, &jb.sl);
        }
        Ok(lost)
    }
}

/// Three parties on three threads; the harness plays the client (it shares inputs and reconstructs outputs). Each
/// party's protocol code sees only its own shares, keys and messages. Implements [`RamBackend`].
pub struct TreeCluster {
    pub parties: [TreeParty; 3],
    pub lay: Layout,
    /// The client's randomness (input sharing, initial leaves): a CSPRNG the custodians cannot predict.
    rng: ChaCha20Rng,
    /// Each party's work per access, in access order.
    pub access_log: Vec<[AccessWork; 3]>,
    /// One-way latency added to every message ([`crate::mpc::DelayChan`]); `None` runs over plain channels.
    pub latency: Option<std::time::Duration>,
}

impl TreeCluster {
    /// An all-zero memory (every block placed, with random leaves).
    pub fn new(p: TreeParams, seed: u64) -> Self {
        let lay = Layout::new(p);
        let parties = std::array::from_fn(|me| TreeParty::new(&lay, me, seed));
        let mut c = Self { parties, lay, rng: ChaCha20Rng::seed_from_u64(seed ^ 0x7ee0_5eed_0b1a_57a5), access_log: Vec::new(), latency: None };
        let zeros = vec![0u64; (1usize << p.n_bits) * p.w];
        c.load(&zeros);
        c
    }

    pub fn rnd(&mut self) -> u64 {
        self.rng.next_u64()
    }

    /// Share `plain` into the parties' `(a, b)` vectors without materialising the three share vectors.
    fn share_into(&mut self, plain: &[u64], dst: impl Fn(&mut TreeParty) -> (&mut Vec<u64>, &mut Vec<u64>)) {
        let n = plain.len();
        let rng = &mut self.rng;
        let [p0, p1, p2] = &mut self.parties;
        let (a0, b0) = dst(p0);
        let (a1, b1) = dst(p1);
        let (a2, b2) = dst(p2);
        for v in [&mut *a0, &mut *b0, &mut *a1, &mut *b1, &mut *a2, &mut *b2] {
            v.clear();
            v.resize(n, 0);
        }
        for i in 0..n {
            let (x1, x2) = (rng.next_u64(), rng.next_u64());
            let x0 = plain[i].wrapping_sub(x1).wrapping_sub(x2);
            // P0: (X1, X2), P1: (X2, X0), P2: (X0, X1).
            a0[i] = x1;
            b0[i] = x2;
            a1[i] = x2;
            b1[i] = x0;
            a2[i] = x0;
            b2[i] = x1;
        }
    }

    /// Load a plaintext memory (record-major): random leaves, blocks placed at the deepest bucket of their path with
    /// a free slot (or the stash), position maps filled, everything shared.
    pub fn load(&mut self, plain: &[u64]) {
        let lay = self.lay.clone();
        assert_eq!(plain.len(), (1usize << lay.p.n_bits) * lay.p.w);
        let tn = lay.trees.len();
        let pk = lay.pk();
        let leaves: Vec<Vec<u64>> = lay.trees.iter().map(|sh| (0..1u64 << sh.n_bits).map(|_| self.rnd() & ((1u64 << sh.l) - 1)).collect()).collect();
        for t in 0..tn {
            let sh = lay.trees[t];
            let (z, s, f) = (lay.p.z, lay.p.stash, sh.f());
            let mut buckets = vec![0u64; sh.buckets() * z * f];
            let mut stash = vec![0u64; s * f];
            let mut fill = vec![0usize; sh.buckets()];
            let mut sfill = 0usize;
            for i in 0..1usize << sh.n_bits {
                let leaf = leaves[t][i];
                let content: &[u64] = if t == 0 { &plain[i * sh.w..(i + 1) * sh.w] } else { &leaves[t - 1][i * pk..(i + 1) * pk] };
                let mut slot = vec![1u64, 2 * i as u64 + 1, leaf.wrapping_sub(1u64 << sh.l)];
                slot.extend_from_slice(content);
                let mut placed = false;
                for d in (0..=sh.l).rev() {
                    let bk = (1usize << d) - 1 + (leaf >> (sh.l - d)) as usize;
                    if fill[bk] < z {
                        let o = (bk * z + fill[bk]) * f;
                        buckets[o..o + f].copy_from_slice(&slot);
                        fill[bk] += 1;
                        placed = true;
                        break;
                    }
                }
                if !placed {
                    assert!(sfill < s, "initial placement overflowed the stash");
                    stash[sfill * f..(sfill + 1) * f].copy_from_slice(&slot);
                    sfill += 1;
                }
            }
            self.share_into(&buckets, |p| {
                let tr = &mut p.trees[t];
                (&mut tr.a, &mut tr.b)
            });
            self.share_into(&stash, |p| {
                let tr = &mut p.trees[t];
                (&mut tr.sa, &mut tr.sb)
            });
        }
        // The scan RAM holds the last tree's leaves.
        self.share_into(&leaves[tn - 1], |p| (&mut p.base.mem.a, &mut p.base.mem.b));
        for p in self.parties.iter_mut() {
            for tr in p.trees.iter_mut() {
                tr.evictions = 0;
            }
        }
    }

    fn run3<I: Send, R: Send>(&mut self, inputs: [I; 3], f: impl Fn(&mut TreeParty, &mut DelayChan<MemChan>, I) -> R + Sync) -> [R; 3] {
        let chans = match self.latency {
            Some(l) => delay_mesh(l),
            None => {
                let epoch = std::time::Instant::now();
                mem_mesh().map(|inner| DelayChan { inner, epoch, latency: std::time::Duration::ZERO })
            }
        };
        let f = &f;
        std::thread::scope(|sc| {
            let hs: Vec<_> = self.parties.iter_mut().zip(chans).zip(inputs).map(|((p, mut ch), inp)| sc.spawn(move || f(p, &mut ch, inp))).collect();
            let mut it = hs.into_iter().map(|h| h.join().expect("party thread panicked"));
            [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
        })
    }

    fn work(p: &TreeParty) -> AccessWork {
        AccessWork { rounds: p.ctx.stats.rounds, sent_bytes: p.ctx.stats.sent_bytes, sent_msgs: p.ctx.stats.sent_msgs, mpc: p.gates.stats.clone(), prep: p.prep.clone() }
    }

    /// One access at a shared index; returns each party's shares of the old record.
    pub fn access_shared(&mut self, idx: [RssWord; 3], op: [Op; 3]) -> Result<[RssVec; 3], TreeError> {
        let before: [AccessWork; 3] = std::array::from_fn(|j| Self::work(&self.parties[j]));
        let lay = self.lay.clone();
        let inputs: [(RssWord, Op); 3] = {
            let mut o = op.into_iter();
            std::array::from_fn(|j| (idx[j], o.next().unwrap()))
        };
        let [a, b, c] = self.run3(inputs, |p, ch, (x, op)| p.access(ch, &lay, x, &op));
        let after: [AccessWork; 3] = std::array::from_fn(|j| Self::work(&self.parties[j]));
        self.access_log.push(std::array::from_fn(|j| AccessWork {
            rounds: after[j].rounds - before[j].rounds,
            sent_bytes: after[j].sent_bytes - before[j].sent_bytes,
            sent_msgs: after[j].sent_msgs - before[j].sent_msgs,
            mpc: after[j].mpc.minus(&before[j].mpc),
            prep: PrepStats { rounds: after[j].prep.rounds - before[j].prep.rounds, bytes: after[j].prep.bytes - before[j].prep.bytes },
        }));
        Ok([a?, b?, c?])
    }

    /// Reconstruct one tree's slots (buckets then stash), checking replicas.
    fn open_tree(&self, t: usize) -> Result<(Vec<u64>, Vec<u64>), RamError> {
        let rec = |get: &dyn Fn(&TreeParty) -> (&Vec<u64>, &Vec<u64>)| -> Result<Vec<u64>, RamError> {
            let s: [RssVec; 3] = std::array::from_fn(|j| {
                let (a, b) = get(&self.parties[j]);
                RssVec { a: a.clone(), b: b.clone() }
            });
            crate::rss::reconstruct(&s).map_err(|m| RamError::ReplicaMismatch { component: m.component })
        };
        Ok((rec(&|p| (&p.trees[t].a, &p.trees[t].b))?, rec(&|p| (&p.trees[t].sa, &p.trees[t].sb))?))
    }

    /// Check the ORAM invariants in the clear (for tests): every block of every tree is present exactly once, sits
    /// on the path of the leaf its position map gives, empty slots are all zero, and the scan RAM matches.
    pub fn check_invariants(&self) -> Result<(), String> {
        let lay = &self.lay;
        let tn = lay.trees.len();
        let pk = lay.pk();
        let mut contents: Vec<Vec<Option<Vec<u64>>>> = Vec::new();
        let mut leaf_of: Vec<Vec<u64>> = Vec::new();
        for t in 0..tn {
            let sh = lay.trees[t];
            let f = sh.f();
            let (bk, st) = self.open_tree(t).map_err(|e| format!("tree {t}: {e:?}"))?;
            let mut cont = vec![None; 1 << sh.n_bits];
            let mut lf = vec![0u64; 1 << sh.n_bits];
            let mut visit = |slot: &[u64], where_: Option<usize>| -> Result<(), String> {
                match slot[F_VALID] {
                    0 => {
                        if slot.iter().any(|&w| w != 0) {
                            return Err(format!("tree {t}: empty slot not all zero: {slot:?}"));
                        }
                    }
                    1 => {
                        // The id field is defined modulo 2^(n + 1) (module docs): an index computed by truncation
                        // may carry a multiple of 2^(n + 1) in its high bits.
                        let idf = slot[F_ID] & ((2u64 << sh.n_bits) - 1);
                        if idf % 2 != 1 {
                            return Err(format!("tree {t}: bad id field {idf}"));
                        }
                        let i = (idf / 2) as usize;
                        let leaf = slot[F_LEAF].wrapping_add(1u64 << sh.l);
                        if leaf >> sh.l != 0 {
                            return Err(format!("tree {t}: block {i} leaf {leaf} out of range"));
                        }
                        if let Some(bkt) = where_ {
                            let depth = (usize::BITS - 1 - (bkt + 1).leading_zeros()) as usize;
                            if (1usize << depth) - 1 + (leaf >> (sh.l - depth)) as usize != bkt {
                                return Err(format!("tree {t}: block {i} in bucket {bkt} off its path to leaf {leaf}"));
                            }
                        }
                        if cont[i].is_some() {
                            return Err(format!("tree {t}: block {i} present twice"));
                        }
                        cont[i] = Some(slot[F_DATA..].to_vec());
                        lf[i] = leaf;
                    }
                    v => return Err(format!("tree {t}: valid field {v}")),
                }
                Ok(())
            };
            for (k, slot) in bk.chunks(f).enumerate() {
                visit(slot, Some(k / lay.p.z))?;
            }
            for slot in st.chunks(f) {
                visit(slot, None)?;
            }
            if let Some(i) = cont.iter().position(|c| c.is_none()) {
                return Err(format!("tree {t}: block {i} missing"));
            }
            contents.push(cont);
            leaf_of.push(lf);
        }
        // Position maps.
        for t in 0..tn {
            for i in 0..1usize << lay.trees[t].n_bits {
                let recorded = if t + 1 < tn { contents[t + 1][i / pk].as_ref().unwrap()[i % pk] } else { u64::MAX };
                if t + 1 < tn && recorded != leaf_of[t][i] {
                    return Err(format!("tree {t}: block {i} has leaf {} but its position map says {recorded}", leaf_of[t][i]));
                }
            }
        }
        let base = self.open_base().map_err(|e| format!("scan RAM: {e:?}"))?;
        for i in 0..1usize << lay.trees[tn - 1].n_bits {
            if base[i] != leaf_of[tn - 1][i] {
                return Err(format!("last tree block {i} has leaf {} but the scan RAM says {}", leaf_of[tn - 1][i], base[i]));
            }
        }
        Ok(())
    }

    fn open_base(&self) -> Result<Vec<u64>, RamError> {
        let s: [RssVec; 3] = std::array::from_fn(|j| RssVec { a: self.parties[j].base.mem.a.clone(), b: self.parties[j].base.mem.b.clone() });
        crate::rss::reconstruct(&s).map_err(|m| RamError::ReplicaMismatch { component: m.component })
    }

    /// Number of real blocks in each tree's stash (for tests and measurements).
    pub fn stash_occupancy(&self) -> Vec<usize> {
        (0..self.lay.trees.len())
            .map(|t| {
                let f = self.lay.trees[t].f();
                let sh: [RssVec; 3] = std::array::from_fn(|j| RssVec { a: self.parties[j].trees[t].sa.clone(), b: self.parties[j].trees[t].sb.clone() });
                let st = crate::rss::reconstruct(&sh).expect("stash replicas");
                st.chunks(f).filter(|s| s[F_VALID] == 1).count()
            })
            .collect()
    }

    /// Input-independent preprocessing per party so far (the scan RAM's DPF generation).
    pub fn prep_cost(&self) -> [PrepStats; 3] {
        std::array::from_fn(|j| self.parties[j].prep.clone())
    }
}

impl RamBackend for TreeCluster {
    fn n_bits(&self) -> usize {
        self.lay.p.n_bits
    }
    fn w(&self) -> usize {
        self.lay.p.w
    }
    fn load(&mut self, plain: &[u64]) {
        TreeCluster::load(self, plain)
    }
    fn open_memory(&self) -> Result<Vec<u64>, RamError> {
        let (bk, st) = self.open_tree(0)?;
        let sh = self.lay.trees[0];
        let f = sh.f();
        let mut mem = vec![0u64; (1usize << sh.n_bits) * sh.w];
        let mut seen = vec![false; 1 << sh.n_bits];
        for slot in bk.chunks(f).chain(st.chunks(f)) {
            if slot[F_VALID] == 1 {
                let i = ((slot[F_ID] & ((2u64 << sh.n_bits) - 1)) / 2) as usize;
                assert!(!seen[i], "block {i} present twice");
                seen[i] = true;
                mem[i * sh.w..(i + 1) * sh.w].copy_from_slice(&slot[F_DATA..]);
            }
        }
        assert!(seen.iter().all(|&s| s), "a block is missing from tree 0");
        Ok(mem)
    }
    fn share_words(&mut self, v: &[u64]) -> [Vec<RssWord>; 3] {
        let s = crate::rss::share_plain(v, || self.rnd());
        std::array::from_fn(|j| (0..v.len()).map(|i| s[j].word(i)).collect())
    }
    fn share_vec(&mut self, v: &[u64]) -> [RssVec; 3] {
        crate::rss::share_plain(v, || self.rnd())
    }
    fn read_batch_shared(&mut self, idx: [Vec<RssWord>; 3]) -> Result<[Vec<RssVec>; 3], RamError> {
        let mut out: [Vec<RssVec>; 3] = Default::default();
        for k in 0..idx[0].len() {
            let r = self.access_shared([idx[0][k], idx[1][k], idx[2][k]], [Op::Read, Op::Read, Op::Read])?;
            for (j, v) in r.into_iter().enumerate() {
                out[j].push(v);
            }
        }
        Ok(out)
    }
    fn add_batch_shared(&mut self, idx: [Vec<RssWord>; 3], delta: [Vec<RssVec>; 3]) -> Result<(), RamError> {
        for k in 0..idx[0].len() {
            self.access_shared([idx[0][k], idx[1][k], idx[2][k]], std::array::from_fn(|j| Op::Add(delta[j][k].clone())))?;
        }
        Ok(())
    }
    fn write_shared(&mut self, idx: [RssWord; 3], val: [RssVec; 3]) -> Result<(), RamError> {
        let [v0, v1, v2] = val;
        self.access_shared(idx, [Op::Write(v0), Op::Write(v1), Op::Write(v2)])?;
        Ok(())
    }
    /// Every byte the parties sent, including the dealt correction words and the scan RAM's DPF generation (both
    /// produced by the custodians, as for the scan backend with dealer-free preprocessing); the split is in
    /// [`TreeCluster::access_log`] and [`TreeCluster::prep_cost`]. Rounds exclude the DPF generation's.
    fn cost(&self) -> CostReport {
        CostReport {
            online_bytes: std::array::from_fn(|j| self.parties[j].ctx.stats.sent_bytes),
            rounds: self.parties[0].ctx.stats.rounds - self.parties[0].prep.rounds,
            dealer_bytes: [0; 3],
        }
    }
}

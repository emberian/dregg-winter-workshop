//! Addressed extension leaves, two directed paths and the depth-eight
//! canopies. Only the roots cross the commitment boundary. The two
//! canopy reads and the fold selector share one BinExtShout argument.

use super::*;
use crate::bshout::{BinExtShoutSpec, BinExtShoutValRange};
use crate::circuit_layout::SW_W_POS1;
use crate::structured::{CrossSegMask, StructWordLin as W, StructWordTerm as T};
use dsig_binfield::{
    BinDigest,
    merkle::{bin_hash_node, squeeze_bin_digest},
};
use dsig_field::keccak::DOMAIN_NODE;
use dsig_slab::Layout;
use std::collections::BTreeMap;

const LEVELS: [usize; 2] = [11, 7];
const PATHS: usize = 18;
const NODES: usize = 510;

/// The first seven base blocks start at `start`. Four extension
/// blocks follow, then both final blocks, interleaved paths and a
/// joint canopy heap with roots at 2 and 3. Arena positions are
/// specified in slots except for the per-query mirror lanes.
#[derive(Clone, Copy, Debug)]
pub struct WrapAuth {
    pub start: usize,
    pub q_count: usize,
    pub canopy_slot: usize,
    pub mirror_lane: usize,
}

impl WrapAuth {
    pub fn base_blocks(self) -> [usize; 8] {
        [0, 1, 2, 3, 4, 5, 6, 11].map(|i| self.start + i * self.q_count)
    }

    fn ext_blocks(self) -> [usize; 5] {
        [7, 8, 9, 10, 12].map(|i| self.start + i * self.q_count)
    }

    fn paths(self) -> usize {
        self.start + 13 * self.q_count
    }
    fn heap(self) -> usize {
        self.paths() + PATHS * self.q_count - 2
    }
    pub fn end(self) -> usize {
        self.heap() + 512
    }
    pub fn root(self, tree: usize) -> usize {
        self.heap() + 2 + tree
    }

    // First 14 levels alternate the two trees. Tree zero continues
    // alone after its eighth node.
    fn path(self, tree: usize, level: usize) -> usize {
        self.paths() + self.q_count * (if level < 7 { 2 * level + tree } else { level + 7 })
    }

    /// `addresses` is a separate 8-word region with one lane per
    /// addressed node. The lookup prefix already contains the selector.
    #[allow(clippy::too_many_arguments)]
    pub fn emit(
        self,
        ports: &WrapFiberPorts,
        k: &mut StructWordRegion,
        sw: &StructWordRegion,
        addresses: &mut StructWordRegion,
        lookup: &mut BinExtShoutSpec,
        ranges: &mut Vec<LinkRangeRule>,
        triples: &mut Vec<LinkTripleRule>,
    ) {
        let n = self.q_count;
        let instances = k.num_lanes() / 2;
        let seg = k.seg;
        let path = self.paths();
        let count = PATHS * n;
        let heap = self.heap();
        let a = addresses;
        assert_eq!(ports.leaf_blocks, self.base_blocks());
        assert_eq!(lookup.arena_seg, ports.algebra);
        assert_eq!(a.word_vars, 3);
        assert!(n > 0 && self.end() <= instances && count + NODES <= a.num_lanes());
        assert!(5 * n <= 1 << lookup.log_n && self.canopy_slot + 1024 <= 1 << lookup.log_k);
        assert_eq!(self.canopy_slot % 1024, 0);
        assert!(lookup.val_sources.iter().all(|r| r.q_start + r.count <= n || r.q_start >= 5 * n));
        let blocks = self.ext_blocks();
        let payload = |i: usize| i / 5 * 8 + i % 5;
        ranges.push(LinkRangeRule {
            src_seg: ports.algebra,
            src_word_base: 0,
            src_stride_log: 7,
            dst_seg: seg,
            dst_word_base: blocks[0] * 32,
            dst_stride_log: 5,
            count: n,
            word_pairs: (0..17).map(|i| (payload(i), i)).collect(),
        });
        for b in 1..5 {
            let prev = instances + blocks[b - 1];
            let cur = blocks[b];
            triples.push(LinkTripleRule {
                a_seg: seg,
                a_word_base: prev * 32,
                a_stride_log: 5,
                b_seg: ports.algebra,
                b_word_base: 0,
                b_stride_log: 7,
                c_seg: seg,
                c_word_base: cur * 32,
                c_stride_log: 5,
                count: n,
                word_triples: (0..if b == 4 { 12 } else { 17 }).map(|i| (i, payload(17 * b + i), i)).collect(),
            });
            ranges.push(LinkRangeRule {
                src_seg: seg,
                src_word_base: prev * 32,
                src_stride_log: 5,
                dst_seg: seg,
                dst_word_base: cur * 32,
                dst_stride_log: 5,
                count: n,
                word_pairs: (17..25).chain(if b == 4 { 14..16 } else { 0..0 }).map(|w| (w, w)).collect(),
            });
        }
        let cross = |reg: &StructWordRegion, word_idx, lane_base, op| CrossSegMask {
            seg: reg.seg,
            lane_vars: reg.lane_vars,
            word_vars: reg.word_vars,
            word_idx,
            lane_base,
            op,
        };
        let last = blocks[4];
        let prev = (instances + blocks[3]) as i32 - last as i32;
        let xor_prev = |w| W::same(w).with_term(T::shifted(w, ShiftOp::Id, prev));
        k.push_cross_and(
            last,
            n,
            W::from_const(u64::MAX),
            cross(sw, SW_W_POS1 as u32, SW_Q_LANE_BASE, ShiftOp::Id),
            0,
            xor_prev(12).with_const(1 << 56),
        );
        k.push_xor(last, n, xor_prev(13).with_const(DOMAIN_LEAF as u64));
        k.push_xor(last, n, xor_prev(16).with_const(1 << 63));
        for w in 17..25 {
            k.push_xor(blocks[0], n, W::same(w));
            k.push_xor(path, count + NODES, W::same(w));
        }
        k.push_xor(path, count + NODES, W::same(15).with_const(DOMAIN_NODE as u64));
        k.push_xor(path, count + NODES, W::same(16).with_const(1 << 63));

        // Direction comes from the low bit of the actual child index.
        // Address lanes store child, shifted sign bit, tree, level, parent.
        let shift = |w, op| W::zero().with_term(T::same(w, op));
        a.push_xor(0, count, shift(0, ShiftOp::Sll(63)).with_term(T::same(1, ShiftOp::Id)));
        a.push_xor(0, count, shift(0, ShiftOp::Srl(1)).with_term(T::same(4, ShiftOp::Id)));
        for tree in 0..2 {
            a.push_cross_and(
                tree * n,
                n,
                W::from_const(u64::MAX),
                cross(sw, [SW_W_POS0, SW_W_POS1][tree] as u32, SW_Q_LANE_BASE, ShiftOp::Id),
                0,
                W::same(0),
            );
            for level in 0..LEVELS[tree] {
                let r = self.path(tree, level) - path;
                a.push_xor(r, n, W::same(2).with_const(tree as u64));
                a.push_xor(r, n, W::same(3).with_const(level as u64 + 1));
            }
        }
        for (from, to, distance) in [(2, 15, 2), (15, 18, 1)] {
            a.push_xor(from * n, (to - from) * n, W::same(0).with_term(T::shifted(4, ShiftOp::Id, -((distance * n) as i32))));
        }
        for (from, to, distance) in [(0, 15, 2), (15, 18, 1)] {
            for w in 0..6 {
                k.push_cross_and(
                    path + from * n,
                    (to - from) * n,
                    W::same(w).with_term(T::same(w + 6, ShiftOp::Id)),
                    cross(a, 1, from * n, ShiftOp::Sar(63)),
                    0,
                    W::same(w).with_term(T::shifted(w, ShiftOp::Id, (instances - distance * n) as i32)),
                );
            }
        }
        // Heap constants and indices. The children of i are 2i and
        // 2i+1. Constrain their numerical indices by the same recurrence.
        for depth in 0..8 {
            let width = 1 << depth;
            for tree in 0..2 {
                let start = count - 2 + (2 + tree) * width;
                a.push_xor(start, width, W::same(2).with_const(tree as u64));
                a.push_xor(start, width, W::same(3).with_const((LEVELS[tree] + 8 - depth) as u64));
            }
        }
        a.push_xor(count, 2, W::same(4));
        for side in 0..2 {
            a.push_xor(
                count,
                254,
                shift(4, ShiftOp::Sll(1)).with_const(side as u64).with_term(T::child(4, ShiftOp::Id, side + 2 - count as i32)),
            );
            for w in 0..6 {
                k.push_xor(
                    heap + 2,
                    254,
                    W::same(w + 6 * side as u32).with_term(T::child(w, ShiftOp::Id, instances as i32 - heap as i32 + side)),
                );
            }
        }
        ranges.push(LinkRangeRule {
            src_seg: a.seg,
            src_word_base: 0,
            src_stride_log: 3,
            dst_seg: seg,
            dst_word_base: path * 32,
            dst_stride_log: 5,
            count: count + NODES,
            word_pairs: vec![(2, 12), (3, 13), (4, 14)],
        });
        // Six words per digest occupy two extension slots. Only the
        // first limb of the second slot is part of the digest.
        let digest = |i: usize| i / 5 * 8 + i % 5;
        ranges.push(LinkRangeRule {
            src_seg: ports.algebra,
            src_word_base: self.canopy_slot * 8,
            src_stride_log: 5,
            dst_seg: seg,
            dst_word_base: (heap + 256) * 32,
            dst_stride_log: 5,
            count: 256,
            word_pairs: (0..12).map(|i| ((i / 6) * 16 + digest(i % 6), i)).collect(),
        });
        for tree in 0..2 {
            let r = self.path(tree, LEVELS[tree] - 1);
            ranges.push(LinkRangeRule {
                src_seg: seg,
                src_word_base: (instances + r) * 32,
                src_stride_log: 5,
                dst_seg: ports.algebra,
                dst_word_base: self.mirror_lane * 64 + tree * 16,
                dst_stride_log: 6,
                count: n,
                word_pairs: (0..6).map(|i| (i, digest(i))).collect(),
            });
            for side in 0..2 {
                let slot = tree * 2 + side;
                let q_start = (1 + slot) * n;
                lookup.val_sources.push(BinExtShoutValRange {
                    q_start,
                    count: n,
                    seg: ports.algebra,
                    lane_vars: lookup.log_k - 3,
                    slot_vars: 3,
                    lane_start: self.mirror_lane,
                    slot_idx: slot,
                });
                a.push_cross_and(
                    r - path,
                    n,
                    W::from_const(u64::MAX),
                    CrossSegMask {
                        seg: lookup.ind_seg,
                        lane_vars: lookup.log_n,
                        word_vars: 0,
                        word_idx: 0,
                        lane_base: q_start,
                        op: ShiftOp::Srl(lookup.addr_bit(0) as u8),
                    },
                    0,
                    shift(4, ShiftOp::Sll(1)).with_const((self.canopy_slot + tree * 512 + side) as u64),
                );
            }
        }
    }

    /// Expand the merged sibling lists, synthesize both sets of paths,
    /// and hash both complete canopies. The caller binds the six words
    /// at each root output to its corresponding PCS commitment.
    #[allow(clippy::too_many_arguments)]
    pub fn fill(
        self,
        layout: &Layout,
        words: &mut [u64],
        keccak: SegId,
        addresses: SegId,
        lookup: &BinExtShoutSpec,
        pos: &[usize],
        symbols: &[[BinExt; 16]],
        openings: &[TreeOpening],
        canopies: &[Vec<BinDigest>; 2],
    ) -> Result<(), BinPcsError> {
        let n = self.q_count;
        if pos.len() != n || symbols.len() != n || openings.len() != 2 || canopies.iter().any(|c| c.len() != 256) {
            return Err(BinPcsError::Shape);
        }
        let k = layout.word_range(keccak).start;
        let instances = layout.word_range(keccak).len() / 64;
        let alg = layout.word_range(lookup.arena_seg).start;
        let ind = layout.word_range(lookup.ind_seg).start;
        let mut digests = vec![[0; 48]; self.end() - self.start];
        for q in 0..n {
            let lane = self.base_blocks()[7] + q;
            let off = k + (instances + lane) * 32;
            for i in 0..6 {
                digests[lane - self.start][i * 8..i * 8 + 8].copy_from_slice(&words[off + i].to_le_bytes());
            }
        }
        let mut hash = |lane: usize, mut state: [u64; 25]| {
            let off = k + lane * 32;
            words[off..off + 25].copy_from_slice(&state);
            keccak_p(&mut state, 12);
            words[off + instances * 32..off + instances * 32 + 25].copy_from_slice(&state);

            state
        };
        for (q, fiber) in symbols.iter().enumerate() {
            let payload: [u64; 80] = core::array::from_fn(|i| fiber[i / 5].0[i % 5].0);
            let mut state = [0; 25];
            for (b, chunk) in payload.chunks(17).enumerate() {
                for (w, x) in state.iter_mut().zip(chunk) {
                    *w ^= *x;
                }
                if b == 4 {
                    state[12] ^= bin_leaf_addr(1, (pos[q] >> 4) as u64);
                    state[13] ^= DOMAIN_LEAF as u64;
                    state[16] ^= 1 << 63;
                }
                state = hash(self.ext_blocks()[b] + q, state);
            }
            squeeze_bin_digest(&state, &mut digests[self.ext_blocks()[4] + q - self.start]);
        }
        let mut addr = vec![[0u64; 5]; PATHS * n + NODES];
        let mut node = |lane: usize, tree: usize, level: usize, child: usize, left: BinDigest, right: BinDigest| {
            let mut state = [0; 25];
            state[..6].copy_from_slice(&digest_words(&left));
            state[6..12].copy_from_slice(&digest_words(&right));
            state[12] = tree as u64;
            state[13] = level as u64;
            state[14] = (child >> 1) as u64;
            state[15] = DOMAIN_NODE as u64;
            state[16] = 1 << 63;
            addr[lane - self.paths()] = [child as u64, (child as u64) << 63, state[12], state[13], state[14]];
            let mut d = [0; 48];
            squeeze_bin_digest(&hash(lane, state), &mut d);
            d
        };
        for tree in 0..2 {
            let mut layer = BTreeMap::new();
            let mut siblings = openings[tree].siblings.iter();
            for (q, &p) in pos.iter().enumerate() {
                let lane = [self.base_blocks()[7], self.ext_blocks()[4]][tree] + q;
                layer.insert(p >> (tree * 4), digests[lane - self.start]);
            }
            for level in 0..LEVELS[tree] + 8 {
                let mut next = BTreeMap::new();
                let mut pairs = BTreeMap::new();
                for (&idx, &d) in &layer {
                    if next.contains_key(&(idx >> 1)) {
                        continue;
                    }
                    let other = layer.get(&(idx ^ 1)).or_else(|| siblings.next()).ok_or(BinPcsError::Shape)?;
                    let (l, r) = if idx & 1 == 0 { (d, *other) } else { (*other, d) };
                    let parent = bin_hash_node(tree as u64, level as u32 + 1, (idx >> 1) as u64, &l, &r);
                    next.insert(idx >> 1, parent);
                    pairs.insert(idx >> 1, (l, r));
                }
                if level < LEVELS[tree] {
                    for (q, &p) in pos.iter().enumerate() {
                        let idx = p >> (tree * 4 + level);
                        let (l, r) = pairs[&(idx >> 1)];
                        let lane = self.path(tree, level) + q;
                        digests[lane - self.start] = node(lane, tree, level + 1, idx, l, r);
                    }
                }
                layer = next;
            }
            if siblings.next().is_some() {
                return Err(BinPcsError::Shape);
            }
        }
        let heap = self.heap();
        for i in (2usize..512).rev() {
            let width = 1 << (i.ilog2() - 1);
            let tree = i / width - 2;
            let index = i % width;
            let child =
                |side| if i >= 256 { canopies[tree][2 * index + side] } else { digests[heap + 2 * i + side - self.start] };
            let level = LEVELS[tree] + 8 - width.ilog2() as usize;
            digests[heap + i - self.start] = node(heap + i, tree, level, 2 * index, child(0), child(1));
        }
        for (lane, row) in addr.iter().enumerate() {
            let off = layout.word_range(addresses).start + lane * 8;
            words[off..off + 5].copy_from_slice(row);
        }
        let put = |words: &mut [u64], slot: usize, d: &BinDigest| {
            let off = alg + slot * 8;
            let dw = digest_words(d);
            words[off..off + 5].copy_from_slice(&dw[..5]);
            words[off + 8] = dw[5];
        };
        for tree in 0..2 {
            let base = self.canopy_slot + tree * 512;
            for (i, d) in canopies[tree].iter().enumerate() {
                put(words, base + 2 * i, d);
            }
            for (q, &p) in pos.iter().enumerate() {
                let lane = self.path(tree, LEVELS[tree] - 1) + q;
                put(words, 8 * (self.mirror_lane + q) + 2 * tree, &digests[lane - self.start]);
                for side in 0..2 {
                    let address = base + 2 * (p >> 11) + side;
                    words[ind + (1 + tree * 2 + side) * n + q] = lookup.encode_ind_word(address);
                }
            }
        }
        Ok(())
    }
}

pub(super) fn digest_words(d: &BinDigest) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(d[i * 8..i * 8 + 8].try_into().unwrap()))
}

use crate::unified::UnifiedStepSpec;
use dsig_binfield::pcs::{BinPcsProof, OpenedFibers, final_codeword};

/// Minimum component layout for the SDW1 verifier. The Keccak segment
/// has free instances above 4,106 for the surrounding verifier.
pub(crate) fn check_space(start: usize, q: usize) -> Result<(), BinPcsError> {
    let need = q.checked_mul(13 + PATHS).and_then(|n| n.checked_add(NODES));
    if need.is_none_or(|n| n > 8192usize.saturating_sub(start)) {
        return Err(BinPcsError::Size);
    }
    Ok(())
}

#[test]
fn packed_permutation_boundary() {
    assert!(check_space(4086, 116).is_ok());
    assert!(check_space(4087, 116).is_err());
    assert!(check_space(usize::MAX, 116).is_err());
}

pub const SEGMENTS: [(&str, usize); 6] = [("fold", 24), ("keccak", 25), ("alg", 23), ("sw", 19), ("ind", 16), ("addresses", 21)];

/// Emit both folds, both addressed leaf hashes, the directed paths and
/// full canopies. Fill a fresh witness from a merged opening. Bind the
/// returned global word positions in the enclosing circuit, in order:
/// two six-word roots, five limbs of the high coefficient, Q groups of
/// (five low codeword limbs, raw draw), then 11 (alpha,beta) pairs.
/// This routine supplies no host verdict. The caller must run TurboSHAKE12
/// over all 8192 instances and fold its claims into the unified proof.
pub fn build(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    raw: &[u64],
    coins: &[(BinExt, BinExt)],
    proof: &BinPcsProof,
    canopies: &[Vec<BinDigest>; 2],
) -> Result<Vec<usize>, BinPcsError> {
    build_at(layout, words, spec, raw, coins, proof, canopies, 0)
}

/// Reserve the first `start` Keccak rows for a preceding argument. The
/// input/output halves share the same instance indices and capacity.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_at(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    raw: &[u64],
    coins: &[(BinExt, BinExt)],
    proof: &BinPcsProof,
    canopies: &[Vec<BinDigest>; 2],
    start: usize,
) -> Result<Vec<usize>, BinPcsError> {
    let params = crate::transition::join::wrap::params().map_err(|_| BinPcsError::Size)?;
    let n = params.queries;
    if raw.len() != n
        || coins.len() != 11
        || proof.final_coeffs.len() != 4097
        || proof.openings.len() != 2
        || spec.bshout.is_some()
        || words.len() != layout.words()
    {
        return Err(BinPcsError::Shape);
    }
    for (key, vars) in SEGMENTS {
        if layout.segment(layout.id(key).ok_or(BinPcsError::Shape)?).vars != vars {
            return Err(BinPcsError::Shape);
        }
    }
    let [fold, k, alg, sw, ind, addresses] = SEGMENTS.map(|(key, _)| layout.id(key).unwrap());
    let subs = Subspaces::coset(26, 26);
    let g = super::super::subspace_g0_invs(26, 26);
    let f = WrapBaseFoldLayout { q_count: n };
    let stage = WrapExtensionFoldLayout { fiber_base: 0, fold_base: 2 * n, chal_lane: 4 * n, q_count: n };
    let auth = WrapAuth { start, q_count: n, canopy_slot: 8192, mirror_lane: stage.end_lane() + 13 };
    check_space(start, n)?;
    debug_assert_eq!(auth.end(), start + n * (13 + PATHS) + NODES);
    let ports = WrapFiberPorts {
        algebra: alg,
        alpha_word: stage.end_lane() * 64 + 24,
        beta_word: (stage.end_lane() + 11) * 64,
        output_word: stage.cw_base() * 64 + 56,
        tw6_word: 128 * 32 + 18,
        leaf_blocks: auth.base_blocks(),
    };
    let selector = WrapSelector { extension: stage, ports };
    let mut lookup = BinExtShoutSpec { arena_seg: alg, ind_seg: ind, log_k: 14, log_n: 10, val_sources: vec![] };
    let mut reg = RowBinExtRegion::new(fold, 12, 3);
    let mut ext = RowBinExtRegion::new(alg, 11, 3);
    ext.packed_gf64_slots = 1 << 7;
    let mut kr = StructWordRegion::new(k, 14, 5);
    let mut wr = StructWordRegion::new(sw, 8, 5);
    let mut ar = StructWordRegion::new(addresses, 12, 3);
    f.emit_rows(&mut reg, &subs, &g);
    stage.emit_rows(&mut ext, &subs, &g);
    f.emit_links(&ports, fold, &mut wr, &mut kr, &mut spec.link_ranges, &mut spec.link_triples, &subs);
    selector.emit(&mut wr, &mut spec.link_ranges, &mut lookup, &subs);
    auth.emit(&ports, &mut kr, &wr, &mut ar, &mut lookup, &mut spec.link_ranges, &mut spec.link_triples);
    spec.word_regions.extend([kr, wr, ar]);
    spec.binext_regions.extend([reg, ext]);

    let (pos, fibers) = f.unpack(raw, &proof.openings[0])?;
    let mut unique = pos.clone();
    unique.sort_unstable();
    unique.dedup();
    let native = OpenedFibers::rebuild_openings(&params, &proof.openings, unique, coins, &subs)?;
    let next = &native.stages[1];
    let pos1: Vec<_> = pos.iter().map(|p| p >> 4).collect();
    let symbols: Vec<[BinExt; 16]> = pos1
        .iter()
        .map(|p| {
            let start = next.queries.binary_search(p).unwrap() * 16;
            next.fibers[start..start + 16].try_into().unwrap()
        })
        .collect();
    let (high, low) = proof.final_coeffs.split_last().unwrap();
    let cw = final_codeword(&params, low, &subs);
    let values: Vec<_> = pos1.iter().map(|&p| cw[p]).collect();
    let k_words = &mut words[layout.word_range(k)];
    let mut zero = [0; 25];
    keccak_p(&mut zero, 12);
    // A preceding transcript already initialized every unused instance.
    if start == 0 {
        for row in k_words[8192 * 32..].chunks_exact_mut(32) {
            row[..25].copy_from_slice(&zero);
        }
    }
    f.fill_leaves(&ports, k_words, &pos, &fibers);
    let got = f.fill(
        &mut words[layout.word_range(fold)],
        &pos,
        &fibers,
        &core::array::from_fn(|s| coins[s].0),
        &core::array::from_fn(|s| coins[s].1),
        &subs,
        &g,
    );
    stage.fill(
        &mut words[layout.word_range(alg)],
        &pos1,
        &symbols,
        &core::array::from_fn(|s| coins[7 + s].0),
        &core::array::from_fn(|s| coins[7 + s].1),
        *high,
        &values,
        &subs,
        &g,
    );
    words[layout.word_range(ind)].fill(lookup.encode_ind_word(stage.high_loc().0 * 8 + 1));
    selector.fill(raw, &got, sw, layout, words, &lookup, &subs);
    auth.fill(layout, words, k, addresses, &lookup, &pos, &symbols, &proof.openings, canopies)?;
    spec.bshout = Some(lookup);
    let mut pins = Vec::new();
    for tree in 0..2 {
        let off = layout.word_range(k).start + (8192 + auth.root(tree)) * 32;
        pins.extend(off..off + 6);
    }
    let alg_start = layout.word_range(alg).start;
    let hi = alg_start + stage.high_loc().0 * 64;
    pins.extend(hi..hi + 5);
    for q in 0..n {
        let off = alg_start + (stage.cw_base() + q) * 64;
        pins.extend(off..off + 5);
        pins.push(layout.word_range(sw).start + (SW_Q_LANE_BASE + q) * 32 + SW_W_RAW_Q);
    }
    for (i, &(alpha, beta)) in coins.iter().enumerate() {
        for (off, c) in [(ports.alpha_word + i * 64, alpha), (ports.beta_word + i * 8, beta)] {
            let off = alg_start + off;
            words[off..off + 5].copy_from_slice(&c.0.map(|x| x.0));
            pins.extend(off..off + 5);
        }
    }
    Ok(pins)
}

#[cfg(test)]
#[test]
#[ignore = "set DWW_WRAP_FIBERS to receiver/fold.fibers with adjacent fold.roots"]
fn authenticated_opening() {
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::{BinTarget, BinTranscript, wire::Reader};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, KeccakCo, SlabProver, SlabVerifier, keccak::Variant};

    let path = std::path::PathBuf::from(std::env::var_os("DWW_WRAP_FIBERS").unwrap());
    let wire = std::fs::read(&path).unwrap();
    let mut r = Reader::new(&wire);
    let coins: Vec<_> = (0..11).map(|_| (r.ext().unwrap(), r.ext().unwrap())).collect();
    let raw: Vec<_> = (0..116).map(|_| r.word().unwrap()).collect();
    let opening = dsig_slab::SlabOpening::from_bytes(r.rest()).unwrap();
    let roots = std::fs::read(path.with_extension("roots")).unwrap();
    let mut r = Reader::new(&roots);
    let expected = r.digests(2).unwrap();
    assert_eq!(expected, [opening.commitment.root, opening.pcs.inner_roots[0]]);
    let canopies = [r.digests(256).unwrap(), r.digests(256).unwrap()];
    r.finish().unwrap();
    let mut spec = UnifiedStepSpec {
        word_regions: vec![],
        binext_regions: vec![],
        link_ranges: vec![],
        link_triples: vec![],
        dynamic_positions: vec![],
        min_link_dims: [0; 3],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        transcript: None,
        squeeze: None,
    };
    let layout = Layout::new(&SEGMENTS).unwrap();
    let mut words = vec![0; layout.words()];
    spec.dynamic_positions = build(&layout, &mut words, &mut spec, &raw, &coins, &opening.pcs, &canopies).unwrap();
    spec.validate(&layout).unwrap();
    let public: Vec<_> = spec.dynamic_positions.iter().map(|&i| words[i]).collect();
    assert_eq!(public.len(), 823);
    assert_eq!(public[..12], expected.iter().flat_map(digest_words).collect::<Vec<_>>());
    let check = |w: &[u64]| spec.check_witness(&Bits { layout: &layout, words: w }, &public);
    check(&words).unwrap();
    let k = layout.id("keccak").unwrap();
    let start = layout.word_range(k).start;
    let auth = WrapAuth { start: 0, q_count: 116, canopy_slot: 8192, mirror_lane: 827 };
    let addresses = layout.word_range(layout.id("addresses").unwrap()).start;
    let alg = layout.word_range(layout.id("alg").unwrap()).start;
    let ind = layout.word_range(layout.id("ind").unwrap()).start;
    for idx in [
        addresses + 1,
        addresses + 4,
        addresses + 2,
        addresses + 3,
        start + auth.ext_blocks()[4] * 32 + 12,
        start + auth.ext_blocks()[4] * 32 + 13,
        start + auth.ext_blocks()[4] * 32 + 16,
        start + auth.ext_blocks()[0] * 32 + 17,
        start + auth.path(1, 2) * 32 + 14,
        start + auth.path(0, 10) * 32 + 13,
        start + (auth.heap() + 256) * 32 + 7,
        start + (auth.heap() + 2) * 32,
        ind + 4 * 116,
        alg + auth.mirror_lane * 64 + 24,
        alg + auth.canopy_slot * 8,
    ] {
        words[idx] ^= 1;
        assert!(check(&words).is_err(), "accepted change to {idx}");
        words[idx] ^= 1;
    }
    let mut detached = words.clone();
    let mut changed = opening.pcs.clone();
    changed.openings[1].siblings[0][0] ^= 1;
    let mut changed_spec = spec.clone();
    changed_spec.link_ranges.clear();
    changed_spec.link_triples.clear();
    changed_spec.word_regions.clear();
    changed_spec.binext_regions.clear();
    changed_spec.bshout = None;
    let pins = build(&layout, &mut detached, &mut changed_spec, &raw, &coins, &changed, &canopies).unwrap();
    assert_eq!(pins, spec.dynamic_positions);
    assert_eq!(changed_spec.spec_digest(), spec.spec_digest());
    assert!(check(&detached).unwrap_err().starts_with("bshout"));
    eprintln!(
        "authenticated {} variables, rows {:?}, links {}/{}, {} public words",
        layout.bit_vars(),
        spec.word_regions.iter().map(|r| r.rows.len()).collect::<Vec<_>>(),
        spec.link_ranges.len(),
        spec.link_triples.len(),
        public.len()
    );
    let run = |w: Vec<u64>| {
        let keccak = KeccakCo { variant: Variant::TurboShake12, seg: k, instances: 8192 };
        let mut rng = XofRng::from_seed([0x76; 32]);
        let mut tp = BinTranscript::new(b"authenticated-wrap");
        let mut sp = SlabProver::commit(layout.clone(), w, BinTarget::Classical128, b"w", &mut tp).unwrap();
        let kp = sp.run(&keccak, &mut rng, &mut tp).unwrap();
        let prior = sp.take_claims();
        let uni = UnifiedStepCo { spec: &spec, vk_digest: spec.spec_digest(), dynamic_values: &public, prior_claims: &prior };
        let up = sp.run(&uni, &mut rng, &mut tp).unwrap();
        let op = sp.open(&mut tp).unwrap();
        eprintln!("unified {} B, opening {} B", up.to_bytes().len(), op.byte_len());
        let mut tv = BinTranscript::new(b"authenticated-wrap");
        let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Classical128, b"w", &mut tv).unwrap();
        sv.run(&keccak, &kp, &mut tv).unwrap();
        let prior = sv.take_claims();
        let uni = UnifiedStepCo { prior_claims: &prior, ..uni };
        sv.run(&uni, &up, &mut tv).is_ok() && sv.finish(&op, &mut tv).is_ok()
    };
    assert!(run(words));
    assert!(!run(detached));
}

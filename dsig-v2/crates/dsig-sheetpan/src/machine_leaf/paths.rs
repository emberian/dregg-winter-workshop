// SPDX-License-Identifier: AGPL-3.0-or-later
//! Machine Common128 Chain CanopyPaths. Each draw owns a 512-slot lane.
//! Both stages share the draw. All 45 paths of each stage share one
//! authenticated 64-digest canopy. No sort, dedup or proof-dependent wiring.
//! Leaf blocks and directed nodes use the same stacked TurboSHAKE12 table,
//! link ranges and XOR triples as transition::wrap, here at width four.
//! Dsig.Sheetpan.MachinePaths defines both the rows and the hash wiring.
//! The witness below evaluates those rows and fills the Keccak table.
use super::*;
use crate::lean_piece::Template;
use crate::structured::{LaneRef, LinkRangeRule, LinkTripleRule, RowBinExtRow};
use dsig_binfield::BinDigest;
use dsig_field::keccak::keccak_p12;
use dsig_slab::{word_ops::ShiftOp, zk::ZkSlabOpening};
use std::{collections::BTreeMap, sync::OnceLock};

const N: usize = 45;
const PATH: [usize; 2] = [8, 6];
const FIRST: usize = 4; // slots [2048, 26624) reserved
const SHARED: usize = FIRST + N;
const LOG: usize = 9;
const STR: usize = LOG + 3;
pub(super) const START: usize = 158;
pub(super) const COUNT: usize = N * (4 + 1 + 8 + 6) + 2 * 63;
#[cfg(test)]
const INNER: usize = LANES + 64 * 3 + 6 * 12;

// The first 256 slots store five GF64 values each. Only individual limbs
// are read there. All references in the second half are full slots unless
// used by the word rows or hashing links.
const BIT: usize = 256;
const OUT: usize = 270;
const SIB: usize = 273; // 14 siblings
const LR: usize = 303; // 14 ordered child pairs
const MUX: usize = 331; // 63 selections per stage
#[cfg(test)]
const BASE: usize = FIRST << STR;

fn packed(i: usize) -> usize {
    (i / 5) * 8 + i % 5
}

fn digest(d: &BinDigest) -> Result<E, String> {
    if d[32..].iter().any(|&x| x != 0) {
        return Err("Machine noncanonical path digest".into());
    }
    let mut x = E::ZERO;
    for (w, bytes) in x.0.iter_mut().zip(d[..32].chunks_exact(8)) {
        *w = GF2_64(u64::from_le_bytes(bytes.try_into().unwrap()));
    }
    Ok(x)
}

/// The only extra messages beyond the duplex. Stage one sends three
/// symbols per draw. Its fourth symbol is computed in the rows below.
pub(super) fn record(proof: &SlabCircuitProof<BinExt192>, inputs: &mut BTreeMap<usize, E>) -> Result<(), String> {
    let ZkSlabOpening::Uniform(o) = &proof.opening;
    record_pcs(&o.pcs, inputs)
}

fn record_pcs(p: &dsig_binfield::BinPcsProof<BinExt192>, inputs: &mut BTreeMap<usize, E>) -> Result<(), String> {
    if p.digest_width.words() != 4
        || p.openings.len() != 2
        || p.canopies.len() != 2
        || p.inner_roots.len() != 1
        || p.openings[0].base_fibers.len() != N * 64
        || !p.openings[0].ext_fibers.is_empty()
        || !p.openings[1].base_fibers.is_empty()
        || p.openings[1].ext_fibers.len() != N * 3
    {
        return Err("Machine canopy fibers".into());
    }
    for (s, h) in PATH.into_iter().enumerate() {
        if p.canopies[s].len() != 64 || p.openings[s].siblings.len() != N * h {
            return Err("Machine canopy paths".into());
        }
        for (i, d) in p.canopies[s].iter().enumerate() {
            inputs.insert((SHARED << LOG) + 64 * s + i, digest(d)?);
        }
        for (i, d) in p.openings[s].siblings.iter().enumerate() {
            inputs.insert(((FIRST + i / h) << LOG) + SIB + 8 * s + i % h, digest(d)?);
        }
    }
    for q in 0..N {
        let base = (FIRST + q) << LOG;
        let a = &p.openings[0].base_fibers[64 * q..][..64];
        let b = &p.openings[1].ext_fibers[3 * q..][..3];
        for (j, &x) in a.iter().chain(b.iter().flat_map(|v| v.0.iter())).enumerate() {
            inputs.entry(base + j / 5).or_insert(E::ZERO).0[j % 5] = x;
        }
    }
    Ok(())
}

// Each continuation region says (MAX & cross) XOR (previous XOR input) = 0.
// Preserve its 25 equations as one LinkTripleRule in the registered key.
// install_constraints has already validated all segment and lane bounds.
// Reject any form for which this representation would lose a term or mask.
fn continued_link(
    region: &StructWordRegion,
    leaf: SegId,
    tree: SegId,
    block: usize,
) -> Result<LinkTripleRule, String> {
    let start = START + block * N;
    let instances = region.num_lanes() / 2;
    if region.seg != tree
        || region.word_vars != 5
        || region.min_row_vars != 0
        || region.rows.len() != 25
        || start + N > instances
    {
        return Err("Machine continuation region".into());
    }
    let delta = i32::try_from(instances - N).map_err(|_| "Machine continuation shift")?;
    let mut word_triples = Vec::with_capacity(25);
    for (j, r) in region.rows.iter().enumerate() {
        let cross = r.b_cross.ok_or("Machine continuation operand")?;
        let [input, prev] = &r.c.terms[..] else {
            return Err("Machine continuation arity".into());
        };
        if r.active_start != start
            || r.active_count != N
            || !r.a.terms.is_empty()
            || r.a.constant != u64::MAX
            || !r.b.terms.is_empty()
            || r.b.constant != 0
            || r.c.constant != 0
            || cross.seg != leaf
            || cross.lane_base != FIRST
            || cross.word_vars != STR
            || cross.lane_vars != VARS - 6 - STR
            || cross.op != ShiftOp::Id
            || input.word_idx as usize != j
            || prev.word_idx != input.word_idx
            || input.op != ShiftOp::Id
            || prev.op != ShiftOp::Id
            || input.lane_ref != LaneRef::Same
            || prev.lane_ref != LaneRef::Shift(delta)
        {
            return Err("Machine continuation equation".into());
        }
        word_triples.push((prev.word_idx as usize, cross.word_idx as usize, input.word_idx as usize));
    }
    let r = &region.rows[0];
    let cross = r.b_cross.unwrap();
    Ok(LinkTripleRule {
        a_seg: region.seg,
        a_word_base: (r.active_start + delta as usize) << region.word_vars,
        a_stride_log: region.word_vars,
        b_seg: cross.seg,
        b_word_base: cross.lane_base << cross.word_vars,
        b_stride_log: cross.word_vars,
        c_seg: region.seg,
        c_word_base: r.active_start << region.word_vars,
        c_stride_log: region.word_vars,
        count: r.active_count,
        word_triples,
    })
}

fn constraints(layout: &Layout, leaf: SegId, tree: SegId, spec: &mut UnifiedStepSpec) -> Result<(), String> {
    static TEMPLATE: OnceLock<Result<Template, String>> = OnceLock::new();
    let tmpl = TEMPLATE
        .get_or_init(|| Template::decode(include_bytes!("../../descriptors/machine_paths.spg")))
        .as_ref()
        .map_err(Clone::clone)?;
    let lanes = layout.segment(tree).vars.checked_sub(11).ok_or("Machine tree width")?;
    tmpl.piece(&[lanes as u64])?
        .install_constraints(layout, &[leaf, tree], spec)
}

// Only destination order is needed here. Each assigned destination occurs
// once in C, so evaluating the installed row with it zero gives its value.
// Bit bindings and the two canopy equalities are checks only.
struct Witness<'a> {
    data: &'a mut [u64],
    words: &'a mut [u64],
    tree: SegId,
    links: &'a [LinkRangeRule],
    triples: &'a [LinkTripleRule],
    rows: &'a [RowBinExtRow],
    row: usize,
}

impl Witness<'_> {
    fn route(&mut self, bits: &StructWordRegion) -> Result<(), String> {
        let draw = &self.links[0];
        for i in 0..draw.count {
            self.data[draw.dst_word_base + (i << draw.dst_stride_log)] =
                self.data[draw.src_word_base + (i << draw.src_stride_log)];
        }
        for row in &bits.rows {
            let [dst] = &row.c.terms[..] else {
                return Err("Machine query destination".into());
            };
            // Nonzero offsets check the fifth limb of a supplied or computed digest.
            if dst.word_idx % 8 != 0 {
                continue;
            }
            for lane in row.active_start..row.active_start + row.active_count {
                let eval = |lin| StructWordRegion::eval_lin(lin, self.data, STR, lane);
                let value = (eval(&row.a) & eval(&row.b)) ^ row.c.constant;
                RowBinExtRegion::write_slot(
                    self.data,
                    LOG,
                    lane,
                    dst.word_idx as usize / 8,
                    E::from_gf64(GF2_64(value)),
                );
            }
        }
        Ok(())
    }

    fn assign(&mut self, dst: usize) {
        let (row, rest) = self.rows.split_first().unwrap();
        self.rows = rest;
        for lane in row.active_start..row.active_start + row.active_count {
            let at = (lane << STR) + dst;
            if dst < BIT * 8 {
                self.data[at] = 0;
            } else {
                self.data[at..at + 8].fill(0);
            }
            let eval = |lin| RowBinExtRegion::eval_lin_words(lin, self.data, LOG, lane);
            let x = eval(&row.a) * eval(&row.b) ^ eval(&row.c);
            if dst < BIT * 8 {
                self.data[at] = x.0[0].0;
            } else {
                RowBinExtRegion::write_slot(self.data, LOG, lane, dst / 8, x);
            }
        }
    }

    // Execute the installed input links, permute, and copy the digest back.
    // The final leafrows-to-leafrows root links check the transcript and
    // must never overwrite it, even when recomputing a changed witness.
    fn block(&mut self, count: usize) -> Result<(), String> {
        let input = self.row * 32;
        let output = input + self.words.len() / 2;
        let mut filled = 0;
        for r in self
            .links
            .iter()
            .filter(|r| r.dst_seg == self.tree && r.dst_word_base == input)
        {
            for i in 0..r.count {
                let base = r.src_word_base + (i << r.src_stride_log);
                let dst = input + (i << r.dst_stride_log);
                for &(a, b) in &r.word_pairs {
                    self.words[dst + b] = self.data[base + a];
                    filled += 1;
                }
            }
        }
        for r in self.triples.iter().filter(|r| r.c_word_base == input) {
            for i in 0..r.count {
                let prev = r.a_word_base + (i << r.a_stride_log);
                let base = r.b_word_base + (i << r.b_stride_log);
                let dst = input + (i << r.c_stride_log);
                for &(a, b, c) in &r.word_triples {
                    self.words[dst + c] = self.words[prev + a] ^ self.data[base + b];
                    filled += 1;
                }
            }
        }
        if filled != 25 * count {
            return Err("Machine path hash input width".into());
        }
        for i in 0..count {
            let mut state = self.words[input + 32 * i..][..25].try_into().unwrap();
            keccak_p12(&mut state);
            self.words[output + 32 * i..][..25].copy_from_slice(&state);
        }
        for r in self
            .links
            .iter()
            .filter(|r| r.src_seg == self.tree && r.src_word_base == output)
        {
            for i in 0..r.count {
                let src = output + (i << r.src_stride_log);
                let dst = r.dst_word_base + (i << r.dst_stride_log);
                for &(a, b) in &r.word_pairs {
                    self.data[dst + b] = self.words[src + a];
                }
                self.data[dst + 4] = 0;
            }
        }
        self.row += count;
        Ok(())
    }

    fn fill(&mut self, bits: &StructWordRegion) -> Result<(), String> {
        self.route(bits)?;
        self.rows = &self.rows[14..]; // bit bindings
        // The first 73 limbs are sent. The two folds and insertion use
        // 732, 18 and 84 further packed limbs in that order.
        for i in 73..73 + 732 + 18 + 84 {
            self.assign(packed(i));
        }
        for j in 0..3 {
            self.assign(8 * (OUT + j));
        }
        for _ in 0..5 {
            self.block(N)?;
        }
        for (stage, h) in PATH.into_iter().enumerate() {
            for level in 0..h {
                let left = LR + 2 * (8 * stage + level);
                self.assign(8 * left);
                self.assign(8 * (left + 1));
                self.block(N)?;
            }
            for level in 0..6 {
                self.block(32 >> level)?;
            }
            for j in 0..63 {
                self.assign(8 * (MUX + 63 * stage + j));
            }
            self.rows = &self.rows[1..]; // compare selected digest to path tip
        }
        if self.row != START + COUNT || !self.rows.is_empty() {
            return Err("Machine path witness schedule".into());
        }
        Ok(())
    }
}

type Queries = [([usize; 12], T); N];

fn build(
    layout: &Layout,
    leaf: SegId,
    tree: SegId,
    spec: &mut UnifiedStepSpec,
    data: &mut [u64],
    words: &mut [u64],
) -> Result<Queries, String> {
    let bits = spec.word_regions.len();
    let ext = spec.binext_regions.len();
    let links = spec.link_ranges.len();
    let triples = spec.link_triples.len();
    constraints(layout, leaf, tree, spec)?;
    if spec.word_regions.len() != bits + 4
        || spec.binext_regions.len() != ext + 1
        || spec.word_regions[bits].rows.len() != 238
        || spec.binext_regions[ext].rows.len() != 1007
        || spec.link_ranges.len() != links + 71
    {
        return Err("Machine path template geometry".into());
    }
    for (i, region) in spec.word_regions[bits + 1..].iter().enumerate() {
        spec.link_triples.push(continued_link(region, leaf, tree, i + 1)?);
    }
    spec.word_regions.truncate(bits + 1);
    Witness {
        data,
        words,
        tree,
        links: &spec.link_ranges[links..],
        triples: &spec.link_triples[triples..],
        rows: &spec.binext_regions[ext].rows,
        row: START,
    }
    .fill(&spec.word_regions[bits])?;
    Ok(std::array::from_fn(|i| {
        let base = (FIRST + i) << LOG;
        (
            std::array::from_fn(|j| base + BIT + 2 + j),
            std::array::from_fn(|j| base + OUT + j),
        )
    }))
}

pub(super) fn install(b: &mut Builder<'_>, tree_words: &mut [u64]) -> Result<Queries, String> {
    let tree = b.layout.id("tree").ok_or("Machine tree missing")?;
    let instances = tree_words.len() / 64;
    let p = &b.shape.params;
    if b.words.len() != 1 << (VARS - 6)
        || tree_words.len() != b.layout.word_range(tree).len()
        || b.spec.transcript.as_ref().map(|t| t.t_calls) != Some(START)
        || START + COUNT > instances
        || p.stage_leaf_bits() != [14, 12]
        || p.queries != N
        || p.canopy_depth(14) != 6
        || p.canopy_depth(12) != 6
        || p.uses_keccak_merkle()
        || p.digest_width().words() != 4
        || p.encoding != OpeningEncoding::CanopyPaths
        || p.fold_schedule != [6, 2]
        || (p.word_vars, p.log_inv_rate, p.domain_offset) != (15, 5, 1 << 20)
        || !(0..N).all(|i| draw(POW + (1 + i) / DUPLEX_RATE, (i + 1) % DUPLEX_RATE) == draw(POW, 1) + i)
    {
        return Err("Machine path geometry".into());
    }
    build(b.layout, b.seg, tree, b.spec, b.words, tree_words)
}

#[test]
fn d12_paths_match_native_and_bind_each_draw() {
    use dsig_binfield::{
        BinPcsParams, BinPcsProof, Destination,
        pcs::{OpenedFibers, TreeOpening},
    };
    use dsig_slab::Bits;
    let plan = dsig_binfield::pcs_plan::hiding_plans(21, BinTarget::Common128, Destination::Chain)
        .find(|row| row.folds == [6, 2])
        .unwrap();
    let p = BinPcsParams::from_row(plan)
        .unwrap()
        .with_encoding(OpeningEncoding::CanopyPaths);
    let sub = p.subspaces(16);
    let h = p.merkle_hash();
    let layout = Layout::new(&[("leafrows", VARS), ("tree", 26)]).unwrap();
    let leaf = layout.id("leafrows").unwrap();
    let tree = layout.id("tree").unwrap();
    let mut words = vec![0; layout.words()];
    let mut input = BinPcsProof::<BinExt192> {
        lane_evals: vec![],
        sumcheck: vec![],
        fold_terms: vec![],
        inner_roots: vec![[0; 48]],
        final_coeffs: vec![],
        pow_nonce: 0,
        openings: vec![
            TreeOpening {
                base_fibers: vec![],
                ext_fibers: vec![],
                siblings: vec![]
            };
            2
        ],
        canopies: vec![vec![[0; 48]; 64]; 2],
        digest_width: p.digest_width(),
    };
    let data = &mut words[layout.word_range(leaf)];
    let elem = |i: usize| BinExt192([GF2_64(i as u64 + 2), GF2_64(i as u64 + 5), GF2_64(i as u64 + 17)]);
    let coins: Vec<_> = (0..8)
        .map(|i| {
            let (a, b) = (elem(2 * i), elem(2 * i + 1));
            for (j, x) in a.0.into_iter().chain(b.0).enumerate() {
                data[draw(95 + i, j)] = x.0;
            }
            (a, b)
        })
        .collect();
    // All four elision positions, both address extremes, and a repeated
    // draw in the last lane. Native verification rebuilds one at a time.
    let mut expected = Vec::new();
    for i in 0..N {
        let j = i % (N - 1);
        let q = if j == 1 { 16383 } else { (j << 8) | ((73 * j) & 255) };
        data[draw(POW, 1) + i] = (1 << 55) | q as u64;
        let mut one = [
            TreeOpening {
                base_fibers: (0..64).map(|u| GF2_64((j * 1000 + u + 1) as u64)).collect(),
                ext_fibers: vec![],
                siblings: vec![],
            },
            TreeOpening {
                base_fibers: vec![],
                ext_fibers: (0..3).map(|u| elem(j * 100 + u)).collect(),
                siblings: vec![],
            },
        ];
        let native = OpenedFibers::rebuild_openings(&p, &one, vec![q], &coins, &sub).unwrap();
        expected.push(native.last_folds[0]);
        let leaves = [
            h.hash_field_leaf(0, q as u64, &one[0].base_fibers),
            h.hash_field_leaf(1, (q >> 2) as u64, &native.stages[1].fibers),
        ];
        for s in 0..2 {
            let op = &mut one[s];
            let at = q >> (2 * s);
            for level in 0..PATH[s] {
                let mut d = [0; 48];
                d[..32].fill((j + level + 10 * s + 1) as u8);
                op.siblings.push(d);
            }
            input.canopies[s][at >> PATH[s]] = h.climb_path(s as u64, at, leaves[s], &op.siblings);
            let dest = &mut input.openings[s];
            dest.siblings.extend(&op.siblings);
            dest.base_fibers.extend(&op.base_fibers);
            dest.ext_fibers.extend(&op.ext_fibers);
        }
    }
    for (s, start) in [ROOT, INNER].into_iter().enumerate() {
        let root = h.canopy_root(s as u64, 14 - 2 * s, &input.canopies[s]).unwrap();
        if s == 1 {
            input.inner_roots[0] = root;
        }
        for (j, x) in digest(&root).unwrap().0[..4].iter().enumerate() {
            data[message(start + j)] = x.0;
        }
    }
    let mut inputs = BTreeMap::new();
    record_pcs(&input, &mut inputs).unwrap();
    for (s, x) in inputs {
        RowBinExtRegion::write_slot(data, 0, s, 0, x);
    }
    for s in 0..2 {
        let d = input.openings[s].siblings.pop().unwrap();
        assert!(record_pcs(&input, &mut BTreeMap::new()).is_err());
        input.openings[s].siblings.push(d);
    }
    let fill = |w: &mut [u64]| {
        let [data, k] = w
            .get_disjoint_mut([layout.word_range(leaf), layout.word_range(tree)])
            .unwrap();
        let mut spec = test_spec();
        let result = build(&layout, leaf, tree, &mut spec, data, k).unwrap();
        assert_eq!(START + COUNT, 1139);
        (spec, result)
    };
    let (spec, queries) = fill(&mut words);
    spec.validate(&layout).unwrap();
    let check = |w: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words: w,
            },
            &[],
        )
    };
    check(&words).unwrap();
    assert_eq!(spec.binext_regions[0].rows.len(), 1007);
    assert_eq!(spec.word_regions[0].rows.len(), 238);
    assert_eq!(spec.link_ranges.len(), 71);
    assert_eq!(spec.link_triples.len(), 3);
    // Independently check each original word region and its lowered link.
    // Flip the final draw's capacity word, its previous state and cross
    // operand separately. No other constraints can cause these refusals.
    let mut original = test_spec();
    constraints(&layout, leaf, tree, &mut original).unwrap();
    for (i, region) in original.word_regions[1..].iter().enumerate() {
        let link = &spec.link_triples[i];
        let mut only = test_spec();
        only.link_triples.push(link.clone());
        let compare = |w: &[u64], expected: bool| {
            let table = Bits {
                layout: &layout,
                words: w,
            };
            assert_eq!(region.check_witness_table(&table).is_ok(), expected);
            assert_eq!(only.check_witness(&table, &[]).is_ok(), expected);
        };
        compare(&words, true);
        let (a, b, c) = link.word_triples[24];
        for at in [
            layout.word_range(tree).start + link.a_word_base + 32 * (N - 1) + a,
            layout.word_range(leaf).start + link.b_word_base + ((N - 1) << STR) + b,
            layout.word_range(tree).start + link.c_word_base + 32 * (N - 1) + c,
        ] {
            words[at] ^= 1;
            compare(&words, false);
            words[at] ^= 1;
        }
        let mut bad = region.clone();
        bad.rows[24].a.constant ^= 1;
        assert!(continued_link(&bad, leaf, tree, i + 1).is_err());
        let mut bad = region.clone();
        bad.rows[0].c.terms[1].lane_ref = LaneRef::Same;
        assert!(continued_link(&bad, leaf, tree, i + 1).is_err());
        let mut bad = region.clone();
        bad.rows[1].b_cross.as_mut().unwrap().lane_base += 1;
        assert!(continued_link(&bad, leaf, tree, i + 1).is_err());
    }
    let first = layout.word_range(leaf).start;
    for ((pos, fold), (q, val)) in queries.into_iter().zip(expected) {
        for (i, slot) in pos.into_iter().enumerate() {
            assert_eq!(words[first + slot * 8], ((q >> i) & 1) as u64);
        }
        assert_eq!(fold.map(|slot| GF2_64(words[first + slot * 8])), val.0);
    }
    // Reject even after recomputing every intermediate and permutation
    // from a changed proof message, with the original registered rows.
    for at in [
        draw(POW, 1),
        draw(95, 3),
        message(ROOT),
        message(INNER + 3),
        BASE + packed(63),
        BASE + packed(72),
        BASE + 8 * SIB,
        BASE + ((N - 1) << STR) + 8 * (SIB + 13),
        (SHARED << STR) + 8 * (64 + 52),
    ] {
        words[first + at] ^= 1;
        let (other, _) = fill(&mut words);
        assert_eq!(other.spec_digest(), spec.spec_digest());
        assert!(check(&words).is_err(), "accepted changed source {at}");
        words[first + at] ^= 1;
    }
    fill(&mut words);
    check(&words).unwrap();
    for at in [
        first + BASE + 8 * BIT + 1,
        first + BASE + 8 * OUT,
        first + BASE + 8 * (OUT + 2) + 4,
        layout.word_range(tree).start + 32 * START + 17,
        layout.word_range(tree).start + 32 * (START + N) + 16,
    ] {
        words[at] ^= 1;
        assert!(check(&words).is_err(), "accepted changed wire {at}");
        words[at] ^= 1;
    }
}

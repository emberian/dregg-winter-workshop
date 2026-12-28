// SPDX-License-Identifier: AGPL-3.0-or-later
//! Machine Common128 Chain CanopyPaths. Each draw owns a 512-slot lane.
//! Both stages share the draw. All 45 paths of each stage share one
//! authenticated 64-digest canopy. No sort, dedup or proof-dependent wiring.
//! Leaf blocks and directed nodes use the same stacked TurboSHAKE12 table,
//! link ranges and XOR triples as transition::wrap, here at width four.
use super::*;
use crate::structured::{LinkRangeRule, LinkTripleRule, StructWordTerm};
use dsig_binfield::{BinDigest, merkle::bin_leaf_addr, pcs::Subspaces};
use dsig_field::keccak::{DOMAIN_LEAF, DOMAIN_NODE, keccak_p12};
use dsig_slab::{word_ops::ShiftOp, zk::ZkSlabOpening};
use std::collections::BTreeMap;

const N: usize = 45;
const PATH: [usize; 2] = [8, 6];
const FIRST: usize = 4; // slots [2048, 26624) reserved
const SHARED: usize = FIRST + N;
const LOG: usize = 9;
const STR: usize = LOG + 3;
pub(super) const START: usize = 158;
pub(super) const COUNT: usize = N * (4 + 1 + 8 + 6) + 2 * 63;
const INNER: usize = LANES + 64 * 3 + 6 * 12;

// The first 256 slots store five GF64 values each. Only individual limbs
// are read there. All references in the second half are full slots unless
// used by the word rows or hashing links.
const BIT: usize = 256;
const OUT: usize = 270;
const SIB: usize = 273; // 14 siblings
const NODE: usize = 287; // 2 leaf digests + 14 parents
const LR: usize = 303; // 14 ordered child pairs
const MUX: usize = 331; // 63 selections per stage
const INDEX: usize = 457; // 14 node addresses
const LEAF: usize = 471; // two leaf addresses
const RAW: usize = 473;
const DELIM: usize = 474;
const TOP: usize = 476;
const ORD: usize = 477;
const NUM: usize = 480; // 0..14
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

fn limb(w: usize) -> Lin {
    Lin::zero().with_term(RowBinExtTerm::same_gf64((w / 8) as u32, (w % 8) as u8))
}
fn fixed(w: usize) -> Lin {
    let mut t = RowBinExtTerm::fixed(((w >> 3) & 511) as u32, 0, (w >> STR) as u32);
    t.gf64_word = Some((w % 8) as u8);
    Lin::zero().with_term(t)
}
fn slot(s: usize) -> Lin {
    Lin::same(s as u32)
}
fn constant(v: GF2_64) -> Lin {
    Lin::constant(E::from_gf64(v))
}

type Triple = [Lin; 3];

struct Rows<'a> {
    data: &'a mut [u64],
    reg: RowBinExtRegion,
    next: usize,
}

impl Rows<'_> {
    // In each of the 45 lanes write a*b+c, and constrain the same
    // equality. Packed outputs are GF64 by construction and by the row.
    fn put(&mut self, dst: usize, a: Lin, b: Lin, c: Lin) -> Lin {
        let target = if dst < BIT * 8 { limb(dst) } else { slot(dst / 8) };
        for lane in FIRST..SHARED {
            let val = |l| RowBinExtRegion::eval_lin_words(l, self.data, LOG, lane);
            let x = val(&a) * val(&b) ^ val(&c);
            if dst < BIT * 8 {
                self.data[(lane << STR) + dst] = x.0[0].0;
            } else {
                RowBinExtRegion::write_slot(self.data, LOG, lane, dst / 8, x);
            }
        }
        self.reg.push_mul(FIRST, N, a, b, c.xor_with(&target));
        target
    }

    fn scalar(&mut self, a: Lin, b: Lin, c: Lin) -> Lin {
        let dst = packed(self.next);
        self.next += 1;
        assert!(dst < BIT * 8);
        self.put(dst, a, b, c)
    }

    // At pair u, j = (stage_index << k) + u. twiddle and point
    // are affine in the bits of j, including the registered coset shift.
    fn coordinate(&mut self, skip: usize, k: usize, f: impl Fn(usize) -> GF2_64) -> Lin {
        let mut v = constant(f(0));
        for i in skip..14 {
            let basis = f(1 << (i - skip + k)) ^ f(0);
            v = self.scalar(slot(BIT + i), constant(basis), v);
        }
        v
    }

    fn fold(&mut self, sub: &Subspaces, stage: usize, mut values: Vec<Triple>) -> Triple {
        let first = 6 * stage;
        let depth = [6usize, 2][stage];
        for local in 0..depth {
            let step = first + local;
            let k = depth - 1 - local;
            let x = self.coordinate(2 * stage, k, |j| sub.twiddle(step, j));
            let y = self.coordinate(2 * stage, k, |j| sub.point(step + 1, j));
            let coin = |j| fixed(draw(BLOCKS + 1 + step, j));
            for u in 0..1 << k {
                let xx = x
                    .clone()
                    .with_const(E::from_gf64(sub.twiddle(step, u) ^ sub.twiddle(step, 0)));
                let yy = y
                    .clone()
                    .with_const(E::from_gf64(sub.point(step + 1, u) ^ sub.point(step + 1, 0)));
                let r: Triple = std::array::from_fn(|j| {
                    let a = if j == 0 { coin(j).xor_with(&xx) } else { coin(j) };
                    self.scalar(coin(j + 3), yy.clone(), a)
                });
                // lo + (lo + hi) * (x + alpha + beta*y) in X³+X+1.
                let lo = &values[2 * u];
                let d: Triple = std::array::from_fn(|j| lo[j].xor_with(&values[2 * u + 1][j]));
                values[u] = if step == 0 {
                    std::array::from_fn(|i| self.scalar(d[0].clone(), r[i].clone(), lo[i].clone()))
                } else {
                    let [a, b, c, ab, ac, bc] =
                        [(0usize, 0usize), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)].map(|(i, j)| {
                            let sum = |t: &Triple| if i == j { t[i].clone() } else { t[i].xor_with(&t[j]) };
                            self.scalar(sum(&d), sum(&r), Lin::zero())
                        });
                    [
                        lo[0].xor_with(&a).xor_with(&b).xor_with(&c).xor_with(&bc),
                        lo[1].xor_with(&a).xor_with(&ab).xor_with(&bc),
                        lo[2].xor_with(&a).xor_with(&b).xor_with(&ac),
                    ]
                    .map(|v| self.scalar(Lin::zero(), Lin::zero(), v))
                };
            }
        }
        values.remove(0)
    }

    // Insert the first fold at q%4, preserving the order of all sent
    // symbols. Low bit orders the selected pair, high bit selects it.
    fn insert(&mut self, f: Triple) -> ([Triple; 4], [usize; 12]) {
        let mut payload = [0; 12];
        let mut ext: [Triple; 4] = std::array::from_fn(|_| std::array::from_fn(|_| Lin::zero()));
        for j in 0..3 {
            let [a, b, c] = [0, 1, 2].map(|i| limb(packed(64 + 3 * i + j)));
            let pair = |this: &mut Self, other: &Lin| {
                let l = this.scalar(slot(BIT), f[j].xor_with(other), f[j].clone());
                let r = l.xor_with(other).xor_with(&f[j]);
                [l, r]
            };
            let [l, r] = pair(self, &a);
            let [s, t] = pair(self, &c);
            for (i, (v, (x, y))) in ext.iter_mut().zip([(l, a), (r, b.clone()), (b, s), (c, t)]).enumerate() {
                payload[3 * i + j] = packed(self.next);
                v[j] = self.scalar(slot(BIT + 1), x.xor_with(&y), x);
            }
        }
        (ext, payload)
    }
}

// A permutation copied from leafrows with optional XOR of the previous
// state. In the canopy the first eight words come from consecutive pairs
// in the shared lane. Every input lane 0..25 is wired, including padding.
struct Hashes<'a> {
    leaf: SegId,
    tree: SegId,
    spec: &'a mut UnifiedStepSpec,
    words: &'a mut [u64],
    instances: usize,
    row: usize,
}

impl Hashes<'_> {
    fn block(
        &mut self,
        data: &mut [u64],
        src: [usize; 25],
        children: Option<usize>,
        count: usize,
        continued: bool,
        dst: Option<(usize, usize)>,
    ) {
        let input = self.row * 32;
        let output = input + self.instances * 32;
        let prev = output - count * 32;
        let link = |base, stride, pairs| LinkRangeRule {
            src_seg: self.leaf,
            src_word_base: base,
            src_stride_log: stride,
            dst_seg: self.tree,
            dst_word_base: input,
            dst_stride_log: 5,
            count,
            word_pairs: pairs,
        };
        if continued {
            self.spec.link_triples.push(LinkTripleRule {
                a_seg: self.tree,
                a_word_base: prev,
                a_stride_log: 5,
                b_seg: self.leaf,
                b_word_base: BASE,
                b_stride_log: STR,
                c_seg: self.tree,
                c_word_base: input,
                c_stride_log: 5,
                count,
                word_triples: (0..25).map(|j| (j, src[j], j)).collect(),
            });
        } else {
            let first = if let Some(c) = children {
                self.spec
                    .link_ranges
                    .push(link(c, 4, (0..8).map(|j| (8 * (j / 4) + j % 4, j)).collect()));
                8
            } else {
                0
            };
            self.spec
                .link_ranges
                .push(link(BASE, STR, (first..25).map(|j| (src[j], j)).collect()));
        }
        if let Some((base, stride)) = dst {
            self.spec.link_ranges.push(LinkRangeRule {
                src_seg: self.tree,
                src_word_base: output,
                src_stride_log: 5,
                dst_seg: self.leaf,
                dst_word_base: base,
                dst_stride_log: stride,
                count,
                word_pairs: (0..4).map(|j| (j, j)).collect(),
            });
        }
        for i in 0..count {
            let mut state = [0; 25];
            for (j, w) in state.iter_mut().enumerate() {
                let at = match children {
                    Some(c) if j < 8 => c + 16 * i + 8 * (j / 4) + j % 4,
                    _ => BASE + (i << STR) + src[j],
                };
                *w = data[at];
                if continued {
                    *w ^= self.words[prev + 32 * i + j];
                }
            }
            self.words[input + 32 * i..][..25].copy_from_slice(&state);
            keccak_p12(&mut state);
            self.words[output + 32 * i..][..25].copy_from_slice(&state);
            if let Some((base, stride)) = dst {
                let at = base + (i << stride);
                data[at..at + 4].copy_from_slice(&state[..4]);
                data[at + 4] = 0;
            }
        }
        self.row += count;
    }

    fn leaf(&mut self, data: &mut [u64], stage: usize, payload: &[usize]) {
        let chunks = payload.chunks(17);
        let n = chunks.len();
        for (i, chunk) in chunks.enumerate() {
            let mut src = [NUM * 8; 25];
            src[..chunk.len()].copy_from_slice(chunk);
            let last = i + 1 == n;
            if last {
                // The two suffixes have respectively 13 and 12 words.
                src[chunk.len()] = (LEAF + stage) * 8;
                src[chunk.len() + 1] = DELIM * 8;
                src[16] = TOP * 8;
            }
            self.block(
                data,
                src,
                None,
                N,
                i != 0,
                last.then_some((BASE + 8 * (NODE + 9 * stage), STR)),
            );
        }
    }

    fn node(stage: usize, level: usize, index: usize) -> [usize; 25] {
        let mut src = [NUM * 8; 25];
        src[8] = (NUM + stage) * 8;
        src[9] = (NUM + level) * 8;
        src[10] = index * 8;
        src[11] = (DELIM + 1) * 8;
        src[16] = TOP * 8;
        src
    }

    fn climb(&mut self, rows: &mut Rows<'_>, stage: usize) {
        for level in 0..PATH[stage] {
            let i = stage * 8 + level;
            let at = NODE + stage * 9 + level;
            let a = slot(at);
            let d = a.xor_with(&slot(SIB + i));
            let l = LR + 2 * i;
            // Scalar bit times a packed four-word digest selects all
            // limbs at once. The other input is the exact sent sibling.
            let left = rows.put(l * 8, slot(BIT + 2 * stage + level), d.clone(), a);
            rows.put((l + 1) * 8, Lin::zero(), Lin::zero(), d.xor_with(&left));
            let mut src = Self::node(stage, level + 1, INDEX + i);
            for j in 0..8 {
                src[j] = (l + j / 4) * 8 + j % 4;
            }
            self.block(rows.data, src, None, N, false, Some((BASE + 8 * (at + 1), STR)));
        }
    }

    fn canopy(&mut self, rows: &mut Rows<'_>, stage: usize) {
        let base = SHARED << STR;
        let mut prev = base + 64 * stage * 8;
        let mut next = base + (128 + 63 * stage) * 8;
        for i in 0..6 {
            let n = 32 >> i;
            let src = Self::node(stage, PATH[stage] + i + 1, ORD);
            self.block(rows.data, src, Some(prev), n, false, Some((next, 3)));
            prev = next;
            next += n * 8;
        }
        // Message columns can cross a five-word packing boundary.
        let root = [ROOT, INNER][stage];
        self.spec.link_ranges.push(LinkRangeRule {
            src_seg: self.leaf,
            src_word_base: prev,
            src_stride_log: 0,
            dst_seg: self.leaf,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..4).map(|j| (j, message(root + j))).collect(),
        });

        // Both stages address their canopy with q[8..14]. Select from
        // the same 64 digests that produced the absorbed root.
        let mut v: Vec<_> = (0..64)
            .map(|j| Lin::zero().with_term(RowBinExtTerm::fixed((64 * stage + j) as u32, 0, SHARED as u32)))
            .collect();
        let mut at = MUX + 63 * stage;
        for i in 0..6 {
            for j in 0..(32 >> i) {
                let a = v[2 * j].clone();
                v[j] = rows.put(8 * at, slot(BIT + 8 + i), a.xor_with(&v[2 * j + 1]), a);
                at += 1;
            }
        }
        rows.reg.push_lin(
            FIRST,
            N,
            v[0].clone().with_same((NODE + 9 * stage + PATH[stage]) as u32),
        );
    }
}

// Route the low fourteen bits of the words immediately after grinding.
// q indexes the base tree. q >> 2 indexes the extension tree and the
// final codeword. Identical draws still consume independent openings.
fn route(rows: &mut Rows<'_>, hashes: &mut Hashes<'_>) {
    let seg = hashes.leaf;
    let mut bits = StructWordRegion::new(seg, VARS - 6 - STR, STR);
    hashes.spec.link_ranges.push(LinkRangeRule {
        src_seg: seg,
        src_word_base: draw(POW, 1),
        src_stride_log: 0,
        dst_seg: seg,
        dst_word_base: BASE + RAW * 8,
        dst_stride_log: STR,
        count: N,
        word_pairs: vec![(0, 0)],
    });
    for i in 0..N {
        let base = BASE + (i << STR);
        rows.data[base + RAW * 8] = rows.data[draw(POW, 1) + i];
    }
    let word = |s: usize| Word::same((8 * s) as u32);
    let mut extract = |dst: usize, shift: usize, mask: u64, tag: u64| {
        let op = if shift == 0 {
            ShiftOp::Id
        } else {
            ShiftOp::Srl(shift as u8)
        };
        bits.push_and(
            FIRST,
            N,
            Word::zero().with_term(StructWordTerm::same((RAW * 8) as u32, op)),
            Word::from_const(mask),
            word(dst).with_const(tag),
        );
        for lane in FIRST..SHARED {
            let x = tag ^ ((rows.data[(lane << STR) + RAW * 8] >> shift) & mask);
            RowBinExtRegion::write_slot(rows.data, LOG, lane, dst, E::from_gf64(GF2_64(x)));
        }
    };
    for i in 0..14 {
        extract(BIT + i, i, 1, 0);
        // The word gate sets limb zero. Bind all five limbs when
        // using this bit as a field scalar or as a PCS coordinate.
        rows.reg
            .push_lin(FIRST, N, slot(BIT + i).xor_with(&limb(8 * (BIT + i))));
    }
    for (stage, h) in PATH.into_iter().enumerate() {
        let skip = 2 * stage;
        extract(
            LEAF + stage,
            skip,
            (1 << (14 - skip)) - 1,
            bin_leaf_addr(stage as u64, 0),
        );
        for j in 0..h {
            let shift = skip + j + 1;
            extract(INDEX + 8 * stage + j, shift, (1 << (14 - shift)) - 1, 0);
        }
    }
    for (s, x) in (0..=14).map(|j| (NUM + j, j as u64)).chain([
        (DELIM, DOMAIN_LEAF as u64),
        (DELIM + 1, DOMAIN_NODE as u64),
        (TOP, 1 << 63),
    ]) {
        bits.push_xor(FIRST, N, word(s).with_const(x));
        for lane in FIRST..SHARED {
            rows.data[(lane << STR) + s * 8] = x;
        }
    }
    for i in 0..32 {
        bits.push_xor(FIRST + i, 1, word(ORD).with_const(i as u64));
        rows.data[((FIRST + i) << STR) + ORD * 8] = i as u64;
    }
    // Four-word digests use the low four limbs of a quintic. Zero
    // the fifth at every source for the packed selection equations.
    for s in SIB..LR {
        bits.push_xor(FIRST, N, Word::same((8 * s + 4) as u32));
    }
    for s in 0..128 {
        bits.push_xor(SHARED, 1, Word::same((8 * s + 4) as u32));
    }
    hashes.spec.word_regions.push(bits);
}

type Queries = [([usize; 12], T); N];

fn build(data: &mut [u64], sub: &Subspaces, hashes: &mut Hashes<'_>) -> Queries {
    let mut reg = RowBinExtRegion::new(hashes.leaf, VARS - 9 - LOG, LOG);
    reg.tail_lane_start = FIRST;
    reg.tail_lane_end = SHARED + 1;
    let mut rows = Rows { data, reg, next: 73 };
    route(&mut rows, hashes);
    let base: Vec<_> = (0..64).map(|i| [limb(packed(i)), Lin::zero(), Lin::zero()]).collect();
    let f = rows.fold(sub, 0, base);
    let (ext, payload) = rows.insert(f);
    let folded = rows.fold(sub, 1, ext.into());
    for (i, x) in folded.into_iter().enumerate() {
        rows.put(8 * (OUT + i), Lin::zero(), Lin::zero(), x);
    }
    hashes.leaf(rows.data, 0, &(0..64).map(packed).collect::<Vec<_>>());
    // Hash the same symbol-major triples as the second fold.
    hashes.leaf(rows.data, 1, &payload);
    for stage in 0..2 {
        hashes.climb(&mut rows, stage);
        hashes.canopy(&mut rows, stage);
    }
    hashes.spec.binext_regions.push(rows.reg);
    std::array::from_fn(|i| {
        let base = (FIRST + i) << LOG;
        (
            std::array::from_fn(|j| base + BIT + 2 + j),
            std::array::from_fn(|j| base + OUT + j),
        )
    })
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
        || !(0..N).all(|i| draw(POW + (1 + i) / DUPLEX_RATE, (i + 1) % DUPLEX_RATE) == draw(POW, 1) + i)
    {
        return Err("Machine path geometry".into());
    }
    let mut hashes = Hashes {
        leaf: b.seg,
        tree,
        spec: b.spec,
        words: tree_words,
        instances,
        row: START,
    };
    let queries = build(b.words, &p.subspaces(16), &mut hashes);
    if hashes.row != START + COUNT {
        return Err("Machine path permutation count".into());
    }
    Ok(queries)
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
        let mut hashes = Hashes {
            leaf,
            tree,
            spec: &mut spec,
            instances: k.len() / 64,
            words: k,
            row: START,
        };
        let result = build(data, &sub, &mut hashes);
        assert_eq!(hashes.row, 1139);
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

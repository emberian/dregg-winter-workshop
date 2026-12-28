// SPDX-License-Identifier: AGPL-3.0-or-later
//! Registered verifier computations for a D12 Machine proof at Cycle Base.
//!
//! Registration fixes the circuit, the duplex schedule and the deferred polynomial.
//! The native producer verifies the entire hiding proof. The Base equations bind the
//! statement, replay the duplex and check grinding. The small key checks the
//! ring switch with its carry. The expanded key moves all six folds into rows
//! and uses the carry for the circuit's word weight. Neither authorizes a spend.
//!
//! The child's field is cubic over GF(2^64). Its limbs embed *separately* into
//! Cycle's quintic field. The exposed lane evaluations are those of the hiding
//! opening on the wire. This code never takes the private witness or mask bank.
use crate::structured::{RowBinExtLin as Lin, RowBinExtRegion, RowBinExtTerm, StructWordLin as Word, StructWordRegion};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::transition::prefix::{Coord, Cycle, Deferred, Program, Recorded, Start};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt as E, BinExt192, BinTarget, GF2_64, pcs::OpeningEncoding};
use dsig_field::duplex::DUPLEX_RATE;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SLAB_CIRCUIT_TRANSCRIPT_TAG, SlabCircuitProof, machine};
use dsig_slab::{Layout, SegId};

mod bank;
mod builder;
mod mask;
mod paths;
mod pcs;

use builder::{Builder, T};
use std::sync::Arc;

const PUBLIC: usize = 37;
const STATE: usize = PUBLIC + 4;
pub(crate) const PATH_ROWS: usize = paths::COUNT;
pub(crate) const PATH_END: usize = paths::START + PATH_ROWS;
const PUBLIC_AT: usize = 55;
const HEADER: usize = 102;
const ROOT: usize = HEADER - 4;
const ABSORBED: usize = 1460;
const SQUEEZED: usize = 113;
const LANES: usize = 738;
const BLOCKS: usize = 94;
const BATCH: usize = BLOCKS - 1 - 21; // 21 rounds, then the bank fold
const POW: usize = BLOCKS + 1 + 15; // eta and alpha, then 15 PCS rounds
const POW_BITS: u32 = 20;

// Run lengths of (absorbed words, exposes a rate block), for the D12 Machine
// receiver. Checked against both the emitted descriptor and the actual verifier.
// Never take a schedule or a round offset from the prover.
fn calls() -> impl Iterator<Item = (usize, bool)> {
    [
        (16, false, 6),
        (8, true, 1),
        (0, true, 3),
        (9, true, 21),
        (0, true, 2),
        (6, true, 20),
        (9, true, 1),
        (16, false, 3),
        (6, true, 1),
        (0, true, 2),
        (9, true, 1),
        (6, true, 19),
        (10, true, 1),
        (6, true, 21),
        (3, true, 1),
        (16, false, 11),
        (16, true, 1),
        (12, true, 6),
        (16, true, 1),
        (12, true, 1),
        (16, false, 24),
        (9, true, 1),
        (6, true, 6),
        (1, true, 1),
        (0, true, 2),
    ]
    .into_iter()
    .flat_map(|(n, draw, count)| std::iter::repeat_n((n, draw), count))
}

// Each of 32 lanes has 16 slots. Slots 0..6 hold two messages, 6..12
// the six products, 12..15 the result. Next are six challenge triples and
// one packed value. Keep unrelated transcript words outside these lanes.
const SMALL_VARS: usize = 20;
const VARS: usize = 26;
const PUBLIC_SLOT: usize = 1280;
const CARRY_START: usize = 1344;
const CARRY_END: usize = CARRY_START + 173;
const STRIDE: usize = 16;
const VALUE: usize = 38 * STRIDE;
const DATA: usize = 40 * STRIDE;
const DRAWS: usize = 1024 * 8;
const _: () =
    assert!(8 * (DATA + ABSORBED.div_ceil(5)) <= DRAWS && DRAWS + DUPLEX_RATE * SQUEEZED <= 8 * PUBLIC_SLOT);

fn message(i: usize) -> usize {
    if (LANES..LANES + 192).contains(&i) {
        let j = i - LANES;
        8 * ((j / 6) * STRIDE + j % 6)
    } else if (LANES - 3..LANES).contains(&i) {
        8 * VALUE + (i - (LANES - 3))
    } else {
        8 * (DATA + i / 5) + i % 5
    }
}

fn draw(block: usize, j: usize) -> usize {
    if (BATCH..BATCH + 6).contains(&block) && j < 3 {
        8 * ((32 + block - BATCH) * STRIDE + j)
    } else {
        DRAWS + DUPLEX_RATE * block + j
    }
}

fn point() -> Vec<Coord> {
    (0..32)
        .flat_map(|i| (12..15).map(move |j| Coord::Slot(STRIDE * i + j)))
        .chain((1..6).flat_map(|k| (0..3).map(move |j| Coord::Slot((32 + k) * STRIDE + j))))
        .collect()
}

/// The capacity used by this proof and the part of the receiver installed at Base.
#[derive(Debug)]
pub struct Capacity {
    pub proof_bytes: usize,
    pub absorbed_words: usize,
    pub squeeze_blocks: usize,
    pub permutations: usize,
    pub leaf_slots: usize,
    pub carry_coordinates: usize,
}

/// A verified native proof's inputs to `Cycle::leaf_verified_held`.
pub struct Record {
    pub state: Vec<u64>,
    pub values: Vec<(usize, E)>,
    pub capacity: Capacity,
}

// A registration owns all receiver-derived tables. No per-proof callback
// can supply a second shape when the Base witness is populated.
#[derive(Clone)]
pub(crate) struct Plan(Arc<machine::Shape>);

impl std::fmt::Debug for Plan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Machine").field(&self.0.header).finish()
    }
}

impl PartialEq for Plan {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = (&self.0, &other.0);
        Arc::ptr_eq(a, b)
            || (a.header == b.header
                && a.public_at == b.public_at
                && a.params.descriptor_words() == b.params.descriptor_words()
                && a.products == b.products
                && a.linear == b.linear
                && a.wiring == b.wiring
                && a.public_runs == b.public_runs
                && a.tiling == b.tiling
                && a.bank == b.bank)
    }
}

impl Eq for Plan {}

/// The caller supplies its expected circuit. Machine fixes the complete plan
/// and the slab statement includes the circuit digest.
pub struct Registration<'a> {
    circuit: &'a LoadedSlabCircuit,
    plan: Plan,
}

impl<'a> Registration<'a> {
    pub fn new(circuit: &'a LoadedSlabCircuit) -> Result<Self, String> {
        if circuit.pub_io_len() != PUBLIC {
            return Err("expected 37 public Machine words".into());
        }
        let shape = machine::shape(circuit, 32).map_err(|e| format!("Machine shape: {e:?}"))?;
        let p = &shape.params;
        if p.target != BinTarget::Common128
            || p.encoding != OpeningEncoding::CanopyPaths
            || p.digest_width().words() != 4
            || p.fold_schedule != [6, 2]
            || (p.bit_vars, p.log_inv_rate, p.final_vars, p.pow_bits, p.queries) != (21, 5, 7, POW_BITS, 45)
            || shape.header.len() != HEADER
            || shape.public_at != PUBLIC_AT
            || shape.header[PUBLIC_AT + PUBLIC] != 32
        {
            return Err("expected the D12 Common128 Chain plan".into());
        }
        Ok(Self {
            circuit,
            plan: Plan(Arc::new(shape)),
        })
    }

    /// Receiver-selected program and circuit. No proof, tape or evaluator input.
    pub fn tree(&self, step: Program, join: Program) -> Result<Cycle, String> {
        if step.state_words() != STATE || step.copies() != 1 {
            return Err("Machine Base needs one copy and 41 state words".into());
        }
        let rec = Recorded::machine(self.plan.0.header.clone(), None, SMALL_VARS, point(), VALUE);
        let map = Deferred {
            index: 0,
            eval: Box::new(fold_remaining),
        };
        Cycle::register_tree_deferred(step, join, Start::Verified(rec), 2, vec![map])
            .map_err(|e| format!("Machine leaf registration: {e:?}"))
    }

    /// The expanded receiver registers the word weight on the circuit itself.
    /// Its point and value are checked outputs of the masked reductions.
    pub fn expanded_tree(&self, step: Program, join: Program) -> Result<Cycle, String> {
        if step.state_words() != STATE || step.copies() != 1 {
            return Err("Machine Base needs one copy and 41 state words".into());
        }
        let shape = self.plan.0.clone();
        if shape.params.domain_offset != 1 << 20 || shape.params.word_vars != 15 {
            return Err("expected the D12 PCS domain".into());
        }
        let point = (CARRY_START..CARRY_END).map(Coord::Slot).collect();
        let rec = Recorded::machine(shape.header.clone(), Some(self.plan.clone()), VARS, point, CARRY_END);
        let map = Deferred {
            index: 0,
            eval: Box::new(move |x| mask::weight(&shape, x)),
        };
        Cycle::register_tree_deferred(step, join, Start::Verified(rec), 2, vec![map])
            .map_err(|e| format!("expanded Machine leaf registration: {e:?}"))
    }

    /// Positional canopy data come from the same opening as the tape.
    /// The path rows independently authenticate these words at the drawn indices.
    pub fn record_expanded(
        &self,
        public: &[u64],
        context: &[u8; 32],
        proof: &SlabCircuitProof<BinExt192>,
    ) -> Result<Record, String> {
        let mut record = self.record(public, context, proof)?;
        let mut inputs = record.values.into_iter().collect();
        paths::record(proof, &mut inputs)?;
        record.values = inputs.into_iter().collect();
        record.capacity.leaf_slots = 1 << (VARS - 9);
        record.capacity.carry_coordinates = CARRY_END - CARRY_START;
        Ok(record)
    }

    /// Check the whole proof at the native receiver before producing the subcomputation.
    pub fn record(
        &self,
        public: &[u64],
        context: &[u8; 32],
        proof: &SlabCircuitProof<BinExt192>,
    ) -> Result<Record, String> {
        if public.len() != PUBLIC {
            return Err("Machine statement length".into());
        }
        let rec = machine::record(self.circuit, public, context, proof).map_err(|e| format!("Machine proof: {e:?}"))?;
        let t = rec.tap;
        if (rec.header_words, rec.lanes, rec.blocks) != (HEADER, LANES, BLOCKS)
            || t.absorbed.len() != ABSORBED
            || t.squeezed.len() != SQUEEZED
            || !calls().eq(t.calls.iter().map(|c| (c.blk_len, c.is_squeeze)))
        {
            return Err("Machine transcript schedule".into());
        }
        let mut state = public.to_vec();
        state.extend(
            context
                .chunks_exact(8)
                .map(|b| u64::from_le_bytes(b.try_into().unwrap())),
        );
        let mut header = self.plan.0.header.clone();
        header[PUBLIC_AT..PUBLIC_AT + PUBLIC].copy_from_slice(public);
        header[PUBLIC_AT + PUBLIC + 1..ROOT - 1].copy_from_slice(&state[PUBLIC..]);
        if header[..ROOT] != t.absorbed[..ROOT] {
            return Err("Machine transcript statement".into());
        }
        // Keep the proof's messages only. Base generates its own draws and intermediates.
        let mut inputs = std::collections::BTreeMap::new();
        for i in ROOT..ABSORBED {
            let w = message(i);
            inputs.entry(w / 8).or_insert(E::ZERO).0[w % 8] = GF2_64(t.absorbed[i]);
        }
        // Check the registered polynomial on the actual masked lane evaluations
        // against the value absorbed before the bank fold.
        let mut words = vec![0; 1 << (SMALL_VARS - 6)];
        for (&slot, x) in &inputs {
            words[8 * slot..8 * slot + 5].copy_from_slice(&x.0.map(|w| w.0));
        }
        for k in BATCH..BATCH + 6 {
            for j in 0..3 {
                words[draw(k, j)] = t.squeezed[k][j];
            }
        }
        first_fold(&mut words);
        let coords: Vec<_> = point()
            .into_iter()
            .map(|c| match c {
                Coord::Slot(i) => RowBinExtRegion::read_slot(&words, 0, i, 0),
                Coord::Bit(_) => unreachable!(),
            })
            .collect();
        if fold_remaining(&coords)? != inputs[&VALUE] {
            return Err("Machine ring switch differs from the registered fold".into());
        }
        let capacity = Capacity {
            proof_bytes: proof.to_bytes().len(),
            absorbed_words: t.absorbed.len(),
            squeeze_blocks: t.squeezed.len(),
            permutations: t.calls.len(),
            leaf_slots: 1 << (SMALL_VARS - 9),
            carry_coordinates: coords.len(),
        };
        Ok(Record {
            state,
            values: inputs.into_iter().collect(),
            capacity,
        })
    }
}

// Six products for (a+b)r in X³+X+1. They are GF64 operations on the
// embedded inputs, and ordinary GF320 polynomials on a Cycle line.
fn products(a: [E; 3], b: [E; 3], r: [E; 3]) -> [E; 6] {
    let [x, y, z] = std::array::from_fn(|i| a[i] ^ b[i]);
    let [u, v, w] = r;
    [
        x * u,
        y * v,
        z * w,
        (x ^ y) * (u ^ v),
        (x ^ z) * (u ^ w),
        (y ^ z) * (v ^ w),
    ]
}

fn result([a, b, c]: [E; 3], [x, y, z, xy, xz, yz]: [E; 6]) -> [E; 3] {
    [a ^ x ^ y ^ z ^ yz, b ^ x ^ xy ^ yz, c ^ x ^ y ^ xz]
}

fn first_fold(words: &mut [u64]) {
    let read = |w: &[u64], slot| std::array::from_fn(|j| RowBinExtRegion::read_slot(w, 0, slot + j, 0));
    let r = read(words, 32 * STRIDE);
    for i in 0..32 {
        let a = read(words, i * STRIDE);
        let p = products(a, read(words, i * STRIDE + 3), r);
        for (j, x) in p.into_iter().chain(result(a, p)).enumerate() {
            RowBinExtRegion::write_slot(words, 4, i, j + 6, x);
        }
    }
}

// Each fold raises total degree by at most one. Pack the result linearly
// in the quintic basis. Never project an arbitrary line point to a limb.
fn fold_remaining(x: &[E]) -> Result<E, String> {
    let x = x.get(..111).ok_or("short Machine carry")?;
    let mut lanes: [[E; 3]; 32] = std::array::from_fn(|i| x[3 * i..3 * i + 3].try_into().unwrap());
    for (k, r) in x[96..].chunks_exact(3).enumerate() {
        for i in 0..(16 >> k) {
            let a = lanes[2 * i];
            lanes[i] = result(a, products(a, lanes[2 * i + 1], r.try_into().unwrap()));
        }
    }
    let mut z = E::ZERO;
    z.0[1] = GF2_64(1);
    let [a, b, c] = lanes[0];
    Ok(a ^ z * (b ^ z * c))
}

// The same nine equations apply at every pair. Reads of r0 use a fixed
// lane. No field embedding of degree three into degree five is assumed.
fn equations(seg: SegId, vars: usize, spec: &mut UnifiedStepSpec) {
    let mut rows = RowBinExtRegion::new(seg, vars - 9 - 4, 4);
    rows.tail_lane_end = 39;
    for (i, js) in [&[0][..], &[1], &[2], &[0, 1], &[0, 2], &[1, 2]]
        .into_iter()
        .enumerate()
    {
        let a = js.iter().fold(Lin::zero(), |a, &j| a.with_same(j).with_same(j + 3));
        let r = js
            .iter()
            .fold(Lin::zero(), |r, &j| r.with_term(RowBinExtTerm::fixed(j, 0, 32)));
        rows.push_mul(0, 32, a, r, Lin::same(6 + i as u32));
    }
    for js in [&[0, 6, 7, 8, 11, 12][..], &[1, 6, 9, 11, 13], &[2, 6, 7, 10, 14]] {
        rows.push_lin(0, 32, js.iter().fold(Lin::zero(), |a, &j| a.with_same(j)));
    }
    spec.binext_regions.push(rows);

    // The transcript touches only the low word of each scalar and the low
    // three of the packed value. Bind every other limb read by a row or carry.
    let mut bits = StructWordRegion::new(seg, vars - 6 - 7, 7);
    for (lane, count, slots, first) in [(0, 32, 6, 1), (32, 6, 3, 1), (38, 1, 1, 3)] {
        for s in 0..slots {
            for j in first..5 {
                bits.push_and(lane, count, Word::zero(), Word::zero(), Word::same(8 * s + j));
            }
        }
    }
    let pow = draw(POW, 0);
    bits.push_and(
        pow / 128,
        1,
        Word::same((pow % 128) as u32),
        Word::from_const((1 << POW_BITS) - 1),
        Word::zero(),
    );
    spec.word_regions.push(bits);
}

/// Extend the leaf's own tape with a zero-origin Machine duplex. The work
/// segment's state ports are precisely the ones Work.Base publishes.
#[allow(clippy::too_many_arguments)]
pub(crate) fn install(
    header: &[u64],
    layout: &Layout,
    program: &Program,
    state: Option<&[u64]>,
    seg: SegId,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    tape: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
) -> Result<(), String> {
    let ports = &program.ports().state_out;
    let state = state.unwrap_or(&[0; STATE]);
    if ports.len() != STATE || state.len() != STATE || header.len() != HEADER {
        return Err("Machine state ports".into());
    }
    let work = layout.id("work").ok_or("Machine state segment")?;
    tape.restart(SLAB_CIRCUIT_TRANSCRIPT_TAG);
    // restart absorbed FORMAT_WORD and the length-prefixed transcript tag.
    let mut pos = 2 + SLAB_CIRCUIT_TRANSCRIPT_TAG.len().div_ceil(8);
    let mut block = 0;
    let mut end = 0;
    for (n, squeeze) in calls() {
        end += n;
        while pos < end {
            let state_index = match pos {
                i if (PUBLIC_AT..PUBLIC_AT + PUBLIC).contains(&i) => Some(i - PUBLIC_AT),
                i if (PUBLIC_AT + PUBLIC + 1..ROOT - 1).contains(&i) => Some(i - PUBLIC_AT - 1),
                _ => None,
            };
            if let Some(i) = state_index {
                tape.absorb_witness_words(work, ports[i], &state[i..i + 1]);
            } else if pos < ROOT {
                tape.absorb_const_word(header[pos]);
            } else {
                let at = message(pos);
                let start = pos;
                while pos + 1 < end && message(pos + 1) == at + pos + 1 - start {
                    pos += 1;
                }
                tape.absorb_witness_words(seg, at, &words[at..at + pos + 1 - start]);
            }
            pos += 1;
        }
        if !squeeze {
            tape.align();
            continue;
        }
        // Draw the entire rate block as in DuplexTap. A later absorb drops
        // unused rate words. Only the selected words enter the equations.
        let mut j = 0;
        while j < DUPLEX_RATE {
            let start = j;
            let at = draw(block, start);
            let offset = tape.squeezed_words();
            while j < DUPLEX_RATE && draw(block, j) == at + j - start {
                words[at + j - start] = tape.draw_word().0;
                j += 1;
            }
            dst.push(SqueezeDstSpan {
                sqz_word_offset: offset,
                sqz_word_stride: 0,
                seg,
                base_word: at,
                stride_words: 0,
                count: 1,
                elem_words: j - start,
            });
        }
        block += 1;
    }
    if (pos, block) != (ABSORBED, SQUEEZED) {
        return Err("Machine tape geometry".into());
    }
    first_fold(words);
    let vars = layout.segment(seg).vars;
    equations(seg, vars, spec);
    if vars == VARS {
        // The transcript reads the actual Work ports. The verifier also needs
        // scalar copies, with the same port permutation and high limbs zero.
        let mut bits = StructWordRegion::new(seg, VARS - 9, 3);
        for j in 1..5 {
            bits.push_xor(PUBLIC_SLOT, PUBLIC, Word::same(j));
        }
        spec.word_regions.push(bits);
        for i in 0..PUBLIC {
            RowBinExtRegion::write_slot(words, 0, PUBLIC_SLOT + i, 0, E::from_gf64(GF2_64(state[i])));
        }
        for (group, chunk) in ports[..PUBLIC].chunks(32).enumerate() {
            spec.link_ranges.push(crate::structured::LinkRangeRule {
                src_seg: work,
                src_word_base: 0,
                src_stride_log: 0,
                dst_seg: seg,
                dst_word_base: 8 * (PUBLIC_SLOT + 32 * group),
                dst_stride_log: 0,
                count: 1,
                word_pairs: chunk.iter().enumerate().map(|(i, &w)| (w, 8 * i)).collect(),
            });
        }
    }
    Ok(())
}

// Fold all 31 remaining pairs in rows in the expanded key. Each pair allocates
// 3 sums, 6 products, 3 reduced limbs and 3 output sums. The final equality is
// to the three absorbed batch words, independently of the deferred weight.
fn ring_rows(b: &mut Builder<'_>) -> T {
    let mut lanes: [T; 32] = std::array::from_fn(|i| std::array::from_fn(|j| i * STRIDE + 12 + j));
    for k in 1..6 {
        let r = std::array::from_fn(|j| (32 + k) * STRIDE + j);
        for i in 0..(32 >> k) {
            let a = lanes[2 * i];
            let diff = b.add(a, lanes[2 * i + 1]);
            let term = b.mul(diff, r);
            lanes[i] = b.add(a, term);
        }
    }
    lanes[0]
}

/// Install after the transcript and leaf digest have filled their own rows.
/// Paths take exactly the tree instances [158,1139) between the two.
pub(crate) fn expand(
    plan: &Plan,
    layout: &Layout,
    seg: SegId,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let tree = layout.id("tree").ok_or("no Machine tree segment")?;
    let leaf = layout.word_range(seg);
    let hashes = layout.word_range(tree);
    if leaf.len() != 1 << (VARS - 6)
        || !spec
            .transcript
            .as_ref()
            .is_some_and(|t| t.keccak_seg == tree && t.t_calls == paths::START)
    {
        return Err("unexpected Machine transcript or scalar capacity".into());
    }
    let [data, tree_words] = words
        .get_disjoint_mut([leaf, hashes])
        .map_err(|_| "overlapping Machine segments")?;
    let mut b = Builder::new(&plan.0, layout, seg, data, spec);
    let ring = ring_rows(&mut b);
    let reduced = mask::install(&mut b)?;
    b.eq(ring, reduced.value);
    let bank = bank::install(&mut b, &reduced.queries)?;
    let queries = paths::install(&mut b, tree_words)?;
    pcs::install(&mut b, &reduced, bank, &queries)?;
    b.finish()
}

#[cfg(test)]
fn test_spec() -> UnifiedStepSpec {
    UnifiedStepSpec {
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
    }
}

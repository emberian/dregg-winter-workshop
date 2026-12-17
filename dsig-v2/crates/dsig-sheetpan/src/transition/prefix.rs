//! One circuit for the two-key SDW1 verifier. The only public data are
//! derived from the receiver's graph and the ordered intermediate states.
//! The joint claim, roots and transcript state are internal wires.
use super::wrap::opening;
use super::*;
use crate::circuit_vm::pin_slot;
use crate::keccak_gkr::packed::{PackedKeccak, SEGMENT_VARS};
use crate::structured::{LinkRangeRule, RowBinExtLin as L, RowBinExtRegion};
use crate::transcript_tape::TranscriptRecorder;
use dsig_binfield::BinDigest;
use dsig_keccak_gkr::Variant;
use dsig_slab::SegId;
#[path = "prefix/inner.rs"]
pub mod inner;
#[path = "prefix/lookup.rs"]
pub mod lookup;
#[path = "prefix/tape.rs"]
pub mod tape;
#[path = "prefix/view.rs"]
pub mod view;
#[path = "prefix/weights.rs"]
pub mod weights;

#[path = "prefix/query.rs"]
mod query;
#[path = "prefix/standard.rs"]
mod standard;
#[path = "prefix/standard_bs.rs"]
mod standard_bs;
#[path = "prefix/standard_claims.rs"]
mod standard_claims;
#[path = "prefix/standard_fft.rs"]
mod standard_fft;
#[path = "prefix/standard_lookup.rs"]
mod standard_lookup;
#[path = "prefix/standard_target.rs"]
mod standard_target;
#[path = "prefix/standard_unified.rs"]
mod standard_unified;
#[path = "prefix/tuple_lookup.rs"]
mod tuple_lookup;
pub use standard::ProjectedVerifier;
#[path = "prefix/forest.rs"]
mod forest;
#[path = "prefix/forest_co.rs"]
mod forest_co;
pub use forest_co::forest_input;
#[path = "prefix/matrix.rs"]
mod matrix;
#[path = "prefix/sparse_fold.rs"]
mod sparse_fold;
pub use forest::FoldedLinks;
pub use forest::{ProofTree, Segment, TreeNode};
pub use standard::LayeredVerifier;

#[path = "prefix/cycle_key.rs"]
mod cycle_key;
#[path = "prefix/cycle_key_wide.rs"]
mod cycle_key_wide;
#[path = "prefix/cycle_work.rs"]
pub mod cycle_work;
#[path = "prefix/payment.rs"]
mod payment;
pub use payment::payment_digest;
pub use payment::payment_digest_wide;
#[path = "prefix/dynamic_header.rs"]
mod dynamic_header;
#[path = "prefix/line_gate.rs"]
mod line_gate;
#[path = "prefix/line_poly.rs"]
mod line_poly;
#[path = "prefix/pin_gate.rs"]
mod pin_gate;
#[path = "prefix/uniform.rs"]
mod uniform;
pub use standard::Cycle;
const MAIN: [&str; 2] = ["left", "right"];
const EXTRA: [[&str; 6]; 2] = [
    ["l0", "l1", "l2", "l3", "l4", "l5"],
    ["r0", "r1", "r2", "r3", "r4", "r5"],
];
const MAGIC: &[u8; 4] = b"SFR2";

/// Receiver-selected output profile. This never changes the source
/// SDW1 relation, the 22 work bits or the Classical128 target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldProfile {
    /// Rate 1/8. Smaller encoded domain.
    Standard,
    /// Rate 1/16. Minimize expected bytes.
    Compact,
    /// Rate 1/16. Reduce directed authentication paths in a successor.
    ThreeStage,
}

impl FoldProfile {
    pub(in crate::transition::join) fn params(
        self,
        vars: usize,
    ) -> Result<dsig_binfield::BinPcsParams, String> {
        if vars != 29 {
            return Err("unsupported folded verifier width".into());
        }
        let (log_rate, folds) = match self {
            Self::Standard => (3, vec![6, 3, 3, 2]),
            Self::Compact => (4, vec![6, 3, 3, 2]),
            Self::ThreeStage => (4, vec![6, 4, 4]),
        };
        dsig_binfield::BinPcsParams::new_with_schedule(
            vars,
            log_rate,
            folds,
            9,
            BinTarget::Classical128,
            22,
        )
        .map_err(reason)
    }
}

struct Evidence {
    keccak: GkrProof,
    lookup: SelfShoutProof,
    views: [UnifiedStepProof; 2],
    opening: SlabOpening,
    trees: [Vec<BinDigest>; 2],
}

impl Evidence {
    fn read(r: &mut Reader<'_>) -> Result<Self, StepError> {
        let keccak = GkrProof::from_bytes(part(r)?).ok_or(StepError::Codec)?;
        let lookup = SelfShoutProof::from_bytes(part(r)?).ok_or(StepError::Codec)?;
        let mut next = || UnifiedStepProof::from_bytes(part(r)?).ok_or(StepError::Codec);
        let views = [next()?, next()?];
        let opening = SlabOpening::from_bytes(part(r)?).ok_or(StepError::Codec)?;
        if !opening.pcs.canopies.is_empty() || opening.pcs.openings.len() != 2 {
            return Err(StepError::Codec);
        }
        let mut tree = || r.digests(256).ok_or(StepError::Codec);
        let trees = [tree()?, tree()?];
        Ok(Self {
            keccak,
            lookup,
            views,
            opening,
            trees,
        })
    }

    // Zero messages of the registered dimensions. The receiver discards
    // every assignment and uses only the fixed equations.
    fn dummy() -> Self {
        let zero = BinExt::ZERO;
        let mut wire = vec![0; GkrProof::encoded_len(Variant::TurboShake12, 32768)];
        wire[0] = Variant::TurboShake12.tag();
        wire[8] = 15;
        let keccak = GkrProof::from_bytes(&wire).unwrap();
        let lookup = SelfShoutProof {
            read: zero,
            k_rounds: vec![vec![zero; 2]; 20],
            t_val: zero,
            e_val: zero,
            prod_rounds: vec![vec![zero; 11]; 13],
            prod_finals: vec![zero; 10],
            one_hot: Some((vec![vec![zero; 3]; 17], [zero; 6])),
            lin_rounds: vec![vec![zero; 2]; 20],
            value: zero,
        };
        let mut left = crate::circuit_layout::build_genesis_dummy_parent([0; 50]).unified;
        left.inner = vec![[zero; 2]; 29];
        let mut right = left.clone();
        right.inner.clear();
        let (opening, trees) = opening::Key::dummy();
        Self {
            keccak,
            lookup,
            views: [left, right],
            opening,
            trees,
        }
    }
}

fn link(spec: &mut UnifiedStepSpec, a: SegId, aw: usize, b: SegId, bw: usize, width: usize) {
    spec.link_ranges.push(LinkRangeRule {
        src_seg: a,
        src_word_base: aw,
        src_stride_log: 0,
        dst_seg: b,
        dst_word_base: bw,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..width).map(|i| (i, i)).collect(),
    });
}

fn read(words: &[u64], slot: usize) -> BinExt {
    RowBinExtRegion::read_slot(words, 0, slot, 0)
}

/// Lift the two Keccak and two lookup claims into the joint coordinates.
/// The final coordinate always selects the view. Every inserted selector
/// bit is a constant row in the receiving segment.
fn boundaries(
    vk: &StepVk,
    layout: &Layout,
    words: &[u64],
    spec: &mut UnifiedStepSpec,
    kg: &PackedKeccak,
    ss: &lookup::PackedLookup,
    seg: SegId,
) -> [Claim; 4] {
    let [(o, ov), (i, iv)] = kg.boundary_slots();
    let [(a, av), (q, qv)] = ss.boundary_slots();
    let mut reg = RowBinExtRegion::new(seg, 4, 5);
    reg.tail_lane_end = 0;
    let inputs = [
        (kg.seg, o.to_vec(), ov, vk.segs.keccak, Some(BinExt::ONE)),
        (kg.seg, i.to_vec(), iv, vk.segs.keccak, Some(BinExt::ZERO)),
        (ss.seg, a, av, vk.segs.canopy, None),
        (ss.seg, q, qv, vk.segs.canopy_q, None),
    ];
    let mut index = 0;
    let claims = inputs.map(|(source, mut low, value, local, io)| {
        let row = &words[layout.word_range(source)];
        let selector = low.pop().unwrap();
        let mut z: Vec<_> = low.iter().map(|&s| read(row, s)).collect();
        if let Some(bit) = io {
            z.push(bit);
        }
        let mut point = vk.layout.lift(local, &z);
        point.push(read(row, selector));
        let base = inner::BOUNDARY + 256 * index;
        for (j, &x) in point.iter().enumerate() {
            if j < low.len() || j == 28 {
                let s = if j == 28 { selector } else { low[j] };
                link(spec, source, 8 * s, seg, base + 8 * j, 5);
            } else {
                reg.push_lin(base / 256, 1, L::same(j as u32).with_const(x));
            }
        }
        link(spec, source, 8 * value, seg, base + 29 * 8, 5);
        index += 1;
        (point, read(row, value))
    });
    spec.binext_regions.push(reg);
    claims
}

fn public(statement: &[u8], views: &[View<'_>]) -> Vec<u64> {
    let mut v = Vec::new();
    for chunk in statement.chunks(8) {
        let mut bytes = [0; 8];
        bytes[..chunk.len()].copy_from_slice(chunk);
        v.push(u64::from_le_bytes(bytes));
    }
    for view in views {
        v.extend_from_slice(&view.pins);
    }
    v
}

/// Public diagnostic interface for a native differential. No fields
/// of this record are consumed by the proof verifier or producer.
pub struct Differential {
    pub statement: Vec<u8>,
    pub transcript_calls: usize,
    pub aligned_state: [u64; 25],
    pub claim: Claim,
}

struct Assembly {
    key: opening::Key,
    words: Vec<u64>,
    values: Vec<u64>,
    trace: Differential,
}

fn build(
    graph: &Graph<'_>,
    outputs: &[State],
    e: &Evidence,
    wiring_only: bool,
) -> Result<Assembly, String> {
    let (statement, views, _) = graph.prepare(outputs).map_err(reason)?;
    if views.len() != 2 || !graph.bridge {
        return Err("expected SDW1 pair".into());
    }
    let values = public(&statement, &views);
    let header = statement.len().div_ceil(8);
    let mut segments = opening::segments();
    segments.retain(|&(name, _)| name != "sponge");
    segments.extend([
        ("kg", SEGMENT_VARS),
        ("ss", lookup::SEGMENT_VARS),
        ("inner", inner::VARS),
        (
            "header",
            6 + (header + 6).next_power_of_two().ilog2() as usize,
        ),
    ]);
    for i in 0..2 {
        segments.push((MAIN[i], view::VARS));
        segments.extend(EXTRA[i].into_iter().zip(weights::VARS));
    }
    let layout = Layout::new(&segments).map_err(reason)?;
    let id = |s: &str| layout.id(s).unwrap();
    let mut words = vec![0; layout.words()];
    let mut spec = opening::empty();
    let mut rec = TranscriptRecorder::new(wrap::LABEL);
    let mut dst = vec![];
    rec.absorb_const_words(&graph.params().map_err(reason)?.descriptor_words());
    rec.absorb_const_words(&graph.layout.descriptor_words());
    rec.absorb_const_count(statement.len());
    let h = id("header");
    let start = layout.word_range(h).start;
    words[start..start + header].copy_from_slice(&values[..header]);
    spec.dynamic_positions.extend(start..start + header);
    rec.absorb_witness_words(h, 0, &values[..header]);
    for (j, chunk) in e.opening.commitment.root.chunks_exact(8).enumerate() {
        words[start + header + j] = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    rec.absorb_witness_words(h, header, &words[start + header..start + header + 6]);
    rec.absorb_const_word(0);
    let kg = PackedKeccak { seg: id("kg") };
    kg.record(
        &mut rec,
        &mut dst,
        &e.keccak,
        &mut words[layout.word_range(kg.seg)],
    )?;
    spec.binext_regions.extend(kg.regions());
    spec.link_ranges.extend(kg.links());
    let ss = lookup::PackedLookup { seg: id("ss") };
    ss.record(
        &mut rec,
        &mut dst,
        &e.lookup,
        &mut words[layout.word_range(ss.seg)],
    )?;
    spec.binext_regions.extend(ss.regions());
    rec.absorb_const_word(1);
    for (i, v) in views.iter().enumerate() {
        let main = id(MAIN[i]);
        view::record(
            &layout,
            main,
            v.vk,
            &v.spec,
            &v.pins,
            &e.views[i],
            &mut rec,
            &mut dst,
            &mut words,
            &mut spec,
        )?;
        let start = layout.word_range(main).start;
        spec.dynamic_positions
            .extend((0..v.pins.len()).map(|j| start + 8 * pin_slot(&v.vk.slots, j) as usize));
    }
    let inner = id("inner");
    let boundary = boundaries(views[0].vk, &layout, &words, &mut spec, &kg, &ss, inner);
    let ports = inner::record(
        &layout, inner, &boundary, &e.views, &mut rec, &mut dst, &mut words,
    )?;
    let mut targets = [BinExt::ZERO; 2];
    let mut coefficients = targets;
    for (i, v) in views.iter().enumerate() {
        let main = id(MAIN[i]);
        let slots = &v.vk.slots;
        view::bind_point(&layout, main, slots, &ports.point[..28], &mut words)?;
        spec.link_ranges.push(LinkRangeRule {
            src_seg: inner,
            src_word_base: ports.point_word,
            src_stride_log: 6,
            dst_seg: main,
            dst_word_base: slots.sc.uni_inner * 64 + 24,
            dst_stride_log: 6,
            count: 28,
            word_pairs: (0..5).map(|j| (j, j)).collect(),
        });
        let out = weights::compile_into(
            &layout,
            main,
            EXTRA[i].map(id),
            v.vk,
            &v.spec,
            &v.pins,
            &mut words,
            &mut spec,
        )?;
        targets[i] = out.target;
        coefficients[i] = out.weight;
        link(
            &mut spec,
            main,
            out.target_word,
            inner,
            ports.target_word + 8 * i,
            5,
        );
        link(
            &mut spec,
            main,
            out.weight_word,
            inner,
            ports.weight_word + 8 * i,
            5,
        );
    }
    inner::compile_into(
        &layout,
        &ports,
        targets,
        coefficients,
        &mut words,
        &mut spec,
    )?;

    let claim = (ports.point, ports.value);
    let (mut key, words, inputs) = opening::build_in(
        layout,
        words,
        spec,
        wrap::transcript::Origin::Joined(rec, dst),
        &claim,
        &e.opening,
        &e.trees,
        wiring_only,
    )?;
    key.pcs = graph.fold_profile.params(key.layout.committed_vars())?;
    let spec = &mut key.spec;
    inputs.internalize(&key.layout, spec, values.len())?;
    let data = inputs.data;
    let base = key.layout.word_range(data).start + inputs.state;
    let state = words[base..base + 25]
        .try_into()
        .map_err(|_| "invalid state width")?;
    link(spec, h, header, data, inputs.root, 6);
    // The inner root is witness, absorbed by the suffix and checked by
    // its second Merkle tree. No public opening ports remain.
    spec.link_ranges.push(LinkRangeRule {
        src_seg: inner,
        src_word_base: ports.point_word,
        src_stride_log: 6,
        dst_seg: data,
        dst_word_base: inputs.point,
        dst_stride_log: 3,
        count: 29,
        word_pairs: (0..5).map(|i| (i, i)).collect(),
    });
    link(spec, inner, ports.value_word, data, inputs.value, 5);
    spec.validate(&key.layout).map_err(reason)?;
    let transcript_calls = spec.transcript.as_ref().ok_or("missing tape")?.t_calls;
    Ok(Assembly {
        key,
        words,
        values,
        trace: Differential {
            statement,
            aligned_state: state,
            transcript_calls,
            claim,
        },
    })
}

fn read_outputs(r: &mut Reader<'_>, len: usize, expected: State) -> Result<Vec<State>, StepError> {
    let mut outputs = Vec::with_capacity(len);
    for _ in 1..len {
        let mut row = [0; 4];
        for w in &mut row {
            *w = r.word().ok_or(StepError::Codec)?;
        }
        outputs.push(row);
    }
    outputs.push(expected);
    Ok(outputs)
}

impl<'a> Graph<'a> {
    /// Choose before issuance or registration. Never infer the profile
    /// from a packet or retry a failed verification under another key.
    pub fn with_fold_profile(mut self, profile: FoldProfile) -> Self {
        self.fold_profile = profile;
        self
    }

    fn read_source(
        &self,
        expected: State,
        source: &[u8],
    ) -> Result<(Vec<State>, Evidence), StepError> {
        if !self.bridge || self.count != 2 {
            return Err(StepError::BadStatement("expected two-seal SDW1 graph"));
        }
        let mut r = Reader::new(source);
        r.tag(wrap::MAGIC).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.nodes.len(), expected)?;
        let evidence = Evidence::read(&mut r)?;
        r.finish().ok_or(StepError::Codec)?;
        Ok((outputs, evidence))
    }
    // Comparing the generated equations is a compiler consistency check.
    // It does not decide whether the assignment satisfies those equations.
    // Issue with the same independently derived key the receiver uses.
    fn assemble(
        &self,
        expected: State,
        source: &[u8],
    ) -> Result<(Vec<State>, Assembly), StepError> {
        let (outputs, evidence) = self.read_source(expected, source)?;
        let registered = self.register_folded()?;
        let mut assembly = build(self, &outputs, &evidence, false).map_err(StepError::Prover)?;
        if !assembly.key.same_registration(&registered.key)
            || registered.values(&outputs)? != assembly.values
        {
            return Err(StepError::BadStatement("registration drift"));
        }
        assembly.key = registered.key;
        Ok((outputs, assembly))
    }

    /// Diagnose the assembled equations without issuing a proof.
    pub fn check_fold_witness(
        &self,
        expected: State,
        source: &[u8],
    ) -> Result<Differential, StepError> {
        let (
            _,
            Assembly {
                key,
                words,
                values,
                trace,
            },
        ) = self.assemble(expected, source)?;
        key.spec
            .check_witness(
                &Bits {
                    layout: &key.layout,
                    words: &words,
                },
                &values,
            )
            .map_err(StepError::Verifier)?;
        Ok(trace)
    }

    /// Issue a single proof of the two-key verifier. No native child
    /// verification verdict is supplied as a premise.
    pub fn fold_join(
        &self,
        expected: State,
        source: &[u8],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let (
            outputs,
            Assembly {
                key, words, values, ..
            },
        ) = self.assemble(expected, source)?;
        let packet = key
            .prove_values(&values, words, seed)
            .map_err(StepError::Prover)?;
        let mut w = Writer::new();
        w.tag(MAGIC);
        for row in &outputs[..outputs.len() - 1] {
            for &x in row {
                w.word(x);
            }
        }
        w.part(&packet);
        Ok(w.finish())
    }

    /// Derive the public statement locally. Neither the joined proof
    /// nor any prover-generated verifier program enters registration.
    pub fn register_folded(&self) -> Result<FoldedVerifier<'_, 'a>, StepError> {
        if !self.bridge || self.count != 2 {
            return Err(StepError::BadStatement("expected two-seal SDW1 graph"));
        }
        let blank = vec![[0; 4]; self.nodes.len()];
        let Assembly { key, .. } =
            build(self, &blank, &Evidence::dummy(), true).map_err(StepError::Verifier)?;
        Ok(FoldedVerifier { graph: self, key })
    }
    /// Opt into the ThreeStage prefix plus a recursive opening proof.
    /// This is a different verifier from the ordinary SFR2 reader.
    pub fn register_compact_fold(&self) -> Result<CompactFold<'_, 'a>, StepError> {
        if self.fold_profile != FoldProfile::ThreeStage {
            return Err(StepError::BadStatement("SFC1 requires ThreeStage"));
        }
        Ok(CompactFold {
            folded: self.register_folded()?,
            opening: wrap::authenticated::AuthenticatedOpening::register()
                .map_err(StepError::Verifier)?,
        })
    }
    pub fn verify_folded(&self, expected: State, packet: &[u8]) -> Result<(), StepError> {
        self.register_folded()?.verify(expected, packet)
    }
}

/// Reuse the compiled wiring across receipts for the same graph.
/// Intermediates are existential, in graph order. Initial anchors, leaf
/// keys and step counts belong to the graph. The receiver supplies the tip.
pub struct FoldedVerifier<'g, 'a> {
    graph: &'g Graph<'a>,
    key: opening::Key,
}
impl FoldedVerifier<'_, '_> {
    fn values(&self, outputs: &[State]) -> Result<Vec<u64>, StepError> {
        let (statement, views, _) = self.graph.prepare(outputs)?;
        Ok(public(&statement, &views))
    }
    pub fn weight_cost(&self) -> String {
        wrap::weight_cost::report(&self.key.layout, &self.key.spec)
    }
    pub fn dimensions(&self) -> (usize, usize, usize, usize) {
        let spec = &self.key.spec;
        (
            self.key.layout.bit_vars(),
            spec.dynamic_positions.len(),
            spec.link_ranges.len(),
            spec.link_ranges
                .iter()
                .map(|r| r.word_pairs.len() * r.count)
                .sum(),
        )
    }
    /// Native differential fixture only. Include the verifier-derived
    /// incoming state and claim so a successor can be tested independently.
    /// This is never accepted as a receipt or an admission verdict.
    pub fn opening_fixture(&self, expected: State, packet: &[u8]) -> Result<Vec<u8>, StepError> {
        let mut r = Reader::new(packet);
        r.tag(MAGIC).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.graph.nodes.len(), expected)?;
        let (state, claim, op) = self
            .key
            .inspect(&self.values(&outputs)?, r.rest())
            .map_err(StepError::Verifier)?;
        let mut w = Writer::new();
        w.tag(b"SFX1");
        for word in state {
            w.word(word);
        }
        w.exts(&claim.0);
        w.ext(claim.1);
        w.part(&op.to_bytes());
        Ok(w.finish())
    }

    /// Pin every graph output, including the seam between consecutive
    /// histories. The receipt cannot choose an existential intermediate.
    pub fn verify_outputs(&self, expected: &[State], packet: &[u8]) -> Result<(), StepError> {
        let mut r = Reader::new(packet);
        r.tag(MAGIC).ok_or(StepError::Codec)?;
        let tip = *expected.last().ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.graph.nodes.len(), tip)?;
        if outputs != expected {
            return Err(StepError::BadStatement("unexpected graph outputs"));
        }
        self.key
            .verify_values(&self.values(expected)?, r.rest())
            .map_err(StepError::Verifier)
    }

    pub fn verify(&self, expected: State, packet: &[u8]) -> Result<(), StepError> {
        let mut r = Reader::new(packet);
        r.tag(MAGIC).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.graph.nodes.len(), expected)?;
        self.key
            .verify_values(&self.values(&outputs)?, r.rest())
            .map_err(StepError::Verifier)
    }
}

const COMPACT_FOLD: &[u8; 4] = b"SFC1";

/// Full receipt with a native SFR2 prefix and a proved opening. The
/// receiver checks the actual reductions. No externally supplied claim,
/// challenge, transcript snapshot or producer decision is accepted.
pub struct CompactFold<'g, 'a> {
    folded: FoldedVerifier<'g, 'a>,
    opening: wrap::authenticated::AuthenticatedOpening,
}

impl CompactFold<'_, '_> {
    pub fn prove(
        &self,
        expected: State,
        source: &[u8],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let mut r = Reader::new(source);
        r.tag(MAGIC).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.folded.graph.nodes.len(), expected)?;
        let packet = self
            .folded
            .key
            .replace_opening(
                &self.folded.values(&outputs)?,
                r.rest(),
                &self.opening,
                seed,
            )
            .map_err(StepError::Prover)?;
        let mut w = Writer::new();
        w.tag(COMPACT_FOLD);
        for row in &outputs[..outputs.len() - 1] {
            for &v in row {
                w.word(v);
            }
        }
        w.part(&packet);
        Ok(w.finish())
    }
    pub fn verify(&self, expected: State, packet: &[u8]) -> Result<(), StepError> {
        let mut r = Reader::new(packet);
        r.tag(COMPACT_FOLD).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.folded.graph.nodes.len(), expected)?;
        self.folded
            .key
            .verify_replacement(&self.folded.values(&outputs)?, r.rest(), &self.opening)
            .map_err(StepError::Verifier)
    }
}

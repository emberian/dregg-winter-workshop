//! A proof of the ThreeStage verifier under a receiver-selected table.
//! Only the public wiring query remains outside the proof. The receiver
//! recomputes its responses from registered data and bound challenges.
use super::tuple_lookup as tuples;
use super::*;
use super::{
    query::Query, standard_claims as claims, standard_lookup as ss, standard_unified as uni,
};
use crate::keccak_gkr::packed::FoldedKeccak;
use wrap::{
    opening::Key,
    successor::{self, Incoming, Scope},
    transcript::Origin,
};

const TAG: &[u8; 4] = b"SFQ1";
const PROFILE: FoldProfile = FoldProfile::ThreeStage;

struct Input {
    kg: GkrProof,
    lookup: SelfShoutProof,
    unified: UnifiedStepProof,
    op: SlabOpening,
}
impl Input {
    fn dummy(child: &Key) -> Result<Self, String> {
        let z = BinExt::ZERO;
        let instances = child.keccak.first().ok_or("child Keccak")?.instances;
        let mut wire = vec![0; GkrProof::encoded_len(Variant::TurboShake12, instances)];
        wire[0] = Variant::TurboShake12.tag();
        wire[8] = instances.ilog2() as u8;
        Ok(Self {
            kg: GkrProof::from_bytes(&wire).ok_or("Keccak shape")?,
            lookup: if child.pcs.bit_vars != 29 {
                SelfShoutProof {
                    read: z,
                    k_rounds: vec![vec![z; 2]; 13],
                    t_val: z,
                    e_val: z,
                    prod_rounds: vec![vec![z; 14]; 7],
                    prod_finals: vec![z; 13],
                    one_hot: None,
                    lin_rounds: vec![vec![z; 2]; 16],
                    value: z,
                }
            } else {
                SelfShoutProof {
                    read: z,
                    k_rounds: vec![vec![z; 2]; 18],
                    t_val: z,
                    e_val: z,
                    prod_rounds: vec![vec![z; 10]; 10],
                    prod_finals: vec![z; 9],
                    one_hot: Some((vec![vec![z; 3]; 14], [z; 6])),
                    lin_rounds: vec![vec![z; 2]; 17],
                    value: z,
                }
            },
            unified: uni::dummy(&child.spec, child.layout.bit_vars())?,
            op: successor::dummy(&child.pcs),
        })
    }
    fn read(r: &mut Reader<'_>, compact: bool) -> Result<Self, StepError> {
        r.tag(if compact { b"SFP1" } else { b"SDF2" })
            .ok_or(StepError::Codec)?;
        let result = Self {
            kg: GkrProof::from_bytes(part(r)?).ok_or(StepError::Codec)?,
            lookup: SelfShoutProof::from_bytes(part(r)?).ok_or(StepError::Codec)?,
            unified: UnifiedStepProof::from_bytes(part(r)?).ok_or(StepError::Codec)?,
            op: SlabOpening::from_bytes(part(r)?).ok_or(StepError::Codec)?,
        };
        if !r.rest().is_empty() {
            return Err(StepError::Codec);
        }
        Ok(result)
    }
}

fn packed_header(child: &Key, digest: &[u8; 50], pins: &[u64]) -> (usize, Vec<u64>) {
    let b = child.statement_for(digest, pins);
    let mut out = Vec::with_capacity(b.len().div_ceil(8));
    for chunk in b.chunks(8) {
        let mut bytes = [0; 8];
        bytes[..chunk.len()].copy_from_slice(chunk);
        out.push(u64::from_le_bytes(bytes));
    }
    (b.len(), out)
}

// The Slab statement is a tag and a 50-byte spec digest followed by
// the public words. Link the unaligned packed bytes directly to the
// original pins so the public interface grows once per query, not twice.
fn bind_header(
    layout: &Layout,
    h: SegId,
    main: SegId,
    digest: &[u8; 50],
    pins: &[u64],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    use crate::structured::{StructWordLin as W, StructWordRegion, StructWordTerm as T};
    use dsig_slab::word_ops::ShiftOp;
    let raw = pins.len() + 8 + 6;
    let range = layout.word_range(h);
    if pins.is_empty() || raw + pins.len() > range.len() {
        return Err("compact header layout".into());
    }
    words[range.start + raw..range.start + raw + pins.len()].copy_from_slice(pins);
    for start in (0..pins.len()).step_by(250) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: main,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: h,
            dst_word_base: raw,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (start..(start + 250).min(pins.len()))
                .map(|i| (uni::compact_pin_word(i), i))
                .collect(),
        });
    }
    let mut reg = StructWordRegion::new(h, layout.segment(h).vars - 6, 0);
    let d = raw as i32 - 7;
    let lo = T::shifted(0, ShiftOp::Sll(16), d);
    let hi = T::shifted(0, ShiftOp::Srl(48), d - 1);
    reg.push_xor(
        7,
        1,
        W::same(0)
            .with_term(lo)
            .with_const(u16::from_le_bytes([digest[48], digest[49]]) as u64),
    );
    if pins.len() > 1 {
        reg.push_xor(8, pins.len() - 1, W::same(0).with_term(lo).with_term(hi));
    }
    reg.push_xor(7 + pins.len(), 1, W::same(0).with_term(hi));
    spec.word_regions.push(reg);
    Ok(())
}

struct Compiled {
    assembly: successor::Assembly,
    query: Query,
    coords: Vec<BinExt>,
    public: Vec<u64>,
    taps: [usize; 3],
}

fn compile(
    child: &Key,
    digest: [u8; 50],
    pins: &[u64],
    input: &Input,
    registration: bool,
) -> Result<Compiled, String> {
    compile_mode(
        child,
        digest,
        pins,
        input,
        registration,
        cycle::Phase::Plain,
    )
}

fn compile_mode(
    child: &Key,
    digest: [u8; 50],
    pins: &[u64],
    input: &Input,
    registration: bool,
    phase: cycle::Phase<'_>,
) -> Result<Compiled, String> {
    let (size, mut public) = packed_header(child, &digest, pins);
    let header = public.len();
    let compact = matches!(child.pcs.bit_vars, 27 | 28);
    let layout = if let Some(program) = phase.program() {
        if !compact {
            return Err("expected compact projected source".into());
        }
        cycle_layout(program, child.pcs.bit_vars)?
    } else {
        let mut segments = successor::segments(13, 25);
        segments.extend([
            ("kg", SEGMENT_VARS),
            (
                "ss",
                if compact {
                    tuples::SEGMENT_VARS
                } else {
                    ss::SEGMENT_VARS
                },
            ),
            ("main", uni::SEGMENT_VARS),
            ("claims", claims::VARS),
            (
                "header",
                6 + (header + 6 + if compact { pins.len() } else { 0 })
                    .next_power_of_two()
                    .ilog2() as usize,
            ),
        ]);
        Layout::new(&segments).map_err(reason)?
    };
    let mut words = vec![0; layout.words()];
    let mut spec = opening::empty();
    let id = |s: &str| layout.id(s).unwrap();
    let mut rec = TranscriptRecorder::new(child.label());
    let mut dst = vec![];
    rec.absorb_const_words(&child.pcs.descriptor_words());
    rec.absorb_const_words(&child.layout.descriptor_words());
    rec.absorb_const_count(size);
    let h = id("header");
    let first = layout.word_range(h).start;

    words[first..first + header].copy_from_slice(&public);
    if let cycle::Phase::Step(job) = phase {
        cycle_key::build(
            &layout,
            id("counter"),
            &job.base,
            &job.step,
            job.kind,
            job.old,
            &mut words,
            &mut spec,
        )?;
        dynamic_header::record(
            &layout,
            h,
            id("main"),
            &public,
            pins,
            &mut rec,
            &mut words,
            &mut spec,
        )?;
        public.clear();
    } else if compact {
        rec.absorb_const_words(&public[..7]);
        rec.absorb_witness_words(h, 7, &public[7..]);
        bind_header(&layout, h, id("main"), &digest, pins, &mut words, &mut spec)?;
        public.clear();
    } else {
        spec.dynamic_positions.extend(first..first + header);
        rec.absorb_witness_words(h, 0, &public);
    }
    for (i, w) in input.op.commitment.root.chunks_exact(8).enumerate() {
        words[first + header + i] = u64::from_le_bytes(w.try_into().unwrap());
    }
    rec.absorb_witness_words(h, header, &words[first + header..first + header + 6]);

    rec.absorb_const_word(0);
    let kg = FoldedKeccak::new(
        id("kg"),
        child.keccak.first().ok_or("child Keccak")?.instances,
    )?;
    kg.record(
        &mut rec,
        &mut dst,
        &input.kg,
        &mut words[layout.word_range(kg.seg)],
    )?;
    spec.binext_regions.extend(kg.regions());
    spec.link_ranges.extend(kg.links());
    rec.absorb_const_word(1);
    let main = id("main");
    let aux = id("claims");
    let prior = if compact {
        let shout = tuples::TupleLookup {
            seg: id("ss"),
            arena: child.layout.id("tuples").unwrap(),
            queries: child.layout.id("reads").unwrap(),
        };
        shout.record(
            &mut rec,
            &mut dst,
            &input.lookup,
            &mut words[layout.word_range(shout.seg)],
        )?;
        spec.binext_regions.extend(shout.regions());
        claims::prepare_tuple(
            &layout,
            main,
            &child.layout,
            &kg,
            &shout,
            &mut words,
            &mut spec,
        )?
    } else {
        let shout = ss::StandardLookup {
            seg: id("ss"),
            arena: child.layout.id("cw").unwrap(),
            queries: child.layout.id("reads").unwrap(),
        };
        shout.record(
            &mut rec,
            &mut dst,
            &input.lookup,
            &mut words[layout.word_range(shout.seg)],
        )?;
        spec.binext_regions.extend(shout.regions());

        claims::prepare(
            &layout,
            main,
            &child.layout,
            &kg,
            &shout,
            &mut words,
            &mut spec,
        )?
    };
    rec.absorb_const_word(2);
    let proof = &input.unified;
    let ports = if matches!(phase, cycle::Phase::Step(_)) {
        uni::record_dynamic(
            &layout,
            main,
            &child.spec,
            pins,
            &prior,
            proof,
            &mut rec,
            &mut dst,
            &mut words,
            &mut spec,
            &digest,
        )?
    } else {
        uni::record(
            &layout,
            main,
            &child.spec,
            pins,
            &prior,
            proof,
            &mut rec,
            &mut dst,
            &mut words,
            &mut spec,
        )?
    };
    public.extend_from_slice(pins);
    let s = &ports.slots;
    if !compact {
        standard_bs::finish(&layout, main, s, &mut words, &mut spec)?;
    }
    standard_fft::finish(
        &layout,
        main,
        s,
        child.spec.fft_gkr.as_ref().ok_or("missing child FFT")?,
        &mut words,
        &mut spec,
    )?;
    let query = Query::new(s);
    let taps = if compact {
        cycle::indices(&query, s)
    } else {
        [0; 3]
    };
    let mut fold = None;
    let (coords, [correction, weight]) = if let cycle::Phase::Step(job) = phase {
        let work = cycle::prepare(
            &layout,
            main,
            &mut words,
            &mut spec,
            job,
            pins,
            &query,
            s,
            child,
            registration,
        )?;
        let pair = work.responses;
        fold = Some(work);
        (vec![], pair)
    } else {
        let coords = query.pin(&layout, main, &words, &mut spec);
        let [correction, weight] = if registration {
            [BinExt::ZERO; 2]
        } else {
            query.evaluate(&child.layout, &child.spec, digest, pins, &coords)?
        };
        (coords, [correction, weight])
    };
    let target = standard_target::finish(&layout, main, aux, s, correction, &mut words, &mut spec)?;
    claims::finish(
        &layout,
        main,
        aux,
        s,
        proof,
        &child.spec,
        [target, weight],
        &mut words,
        &mut spec,
    )?;
    if fold.is_none() {
        for (seg, offset) in [
            (main, standard_target::CORRECTION_WORD),
            (aux, claims::WEIGHT_WORD),
        ] {
            let at = layout.word_range(seg).start + offset;
            spec.dynamic_positions.extend(at..at + 5);
        }
        append_query(&mut public, &coords, [correction, weight]);
    }
    let claim = (ports.point, ports.value);
    let from = Incoming {
        tape: Origin::Joined(rec, dst),
        root: (h, header),
        main,
        point: ports.point_word,
        value: ports.value_word,
    };
    let scope = if registration {
        Scope::Register
    } else {
        Scope::Authenticate
    };
    let step = fold.is_some();
    let mut append = |r: &mut TranscriptRecorder,
                      d: &mut Vec<crate::transcript_tape::SqueezeDstSpan>| {
        fold.as_mut().unwrap().record(r, d)
    };
    let mut assembly = successor::assemble_in(
        &child.pcs,
        &claim,
        &input.op,
        scope,
        layout,
        words,
        spec,
        from,
        if step { Some(&mut append) } else { None },
    )?;
    match phase {
        cycle::Phase::Plain => {}
        cycle::Phase::Base(step, work) => {
            super::work::base(
                &assembly.key.layout,
                main,
                work.program,
                work.start,
                work.tip_pin,
                pins,
                &mut assembly.words,
                &mut assembly.key.spec,
                &mut public,
            )?;
            cycle::base_bind(&mut assembly, &mut public, &step)?;
        }
        cycle::Phase::Step(job) => {
            let at = pins
                .len()
                .checked_sub(cycle::EXTRA + job.program.statement_words())
                .ok_or("work pins")?;
            let layout = &assembly.key.layout;
            let tree = layout.id("tree").ok_or("missing tree segment")?;
            super::work::step(
                layout,
                main,
                job.program,
                job.witness,
                wrap::rows(layout, tree, &child.pcs)?,
                pins,
                at,
                &mut assembly.words,
                &mut assembly.key.spec,
                &mut public,
            )?;
            fold.unwrap().finish(&mut assembly, &mut public)?;
        }
    }
    Ok(Compiled {
        assembly,
        query,
        coords,
        public,
        taps,
    })
}
/// The segments of every key of a cycle registration whose tables have
/// `vars` variables: a compact verifier of one child, the counter, line
/// and pin gates, and the program. The Keccak segment is a quarter of the
/// table. A 28-variable table that these do not fill is completed by a
/// segment no equation reads.
fn cycle_layout(program: &super::work::Program, vars: usize) -> Result<Layout, String> {
    if !matches!(vars, 27 | 28) {
        return Err("unsupported cycle table width".into());
    }
    let mut segments = successor::segments(13, vars - 2);
    segments.extend([
        ("kg", SEGMENT_VARS),
        ("ss", tuples::SEGMENT_VARS),
        ("main", uni::SEGMENT_VARS),
        ("claims", claims::VARS),
        ("header", 20),
    ]);
    segments.extend(cycle::SEGMENTS);
    segments.push(("work", program.vars()));
    let mut layout = Layout::new(&segments).map_err(reason)?;
    if layout.bit_vars() < vars {
        segments.push(("spare", vars - 1));
        layout = Layout::new(&segments).map_err(reason)?;
    }
    if layout.bit_vars() != vars || layout.committed_vars() != vars {
        return Err("cycle segments exceed the table".into());
    }
    Ok(layout)
}

fn append_query(out: &mut Vec<u64>, coords: &[BinExt], response: [BinExt; 2]) {
    for e in coords.iter().chain(&response) {
        out.extend(e.0.map(|v| v.0));
    }
}

pub struct ProjectedVerifier<'g, 'a> {
    child: FoldedVerifier<'g, 'a>,
    key: Key,
    query: Query,
    digest: [u8; 50],
}
impl<'a> Graph<'a> {
    /// Register the whole proof-dependent verifier, before seeing a child.
    pub fn register_projected(&self) -> Result<ProjectedVerifier<'_, 'a>, StepError> {
        if self.fold_profile != PROFILE {
            return Err(StepError::BadStatement("SFQ1 requires ThreeStage"));
        }
        let child = self.register_folded()?;
        let blank = vec![[0; 4]; self.nodes.len()];
        let pins = child.values(&blank)?;
        let dummy = Input::dummy(&child.key).map_err(StepError::Verifier)?;
        let digest = child.key.spec.spec_digest();
        let compiled =
            compile(&child.key, digest, &pins, &dummy, true).map_err(StepError::Verifier)?;
        Ok(ProjectedVerifier {
            child,
            key: compiled.assembly.key,
            query: compiled.query,
            digest,
        })
    }
}
impl ProjectedVerifier<'_, '_> {
    fn assemble(
        &self,
        expected: State,
        source: &[u8],
    ) -> Result<(Vec<State>, Compiled), StepError> {
        let mut r = Reader::new(source);
        r.tag(MAGIC).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.child.graph.nodes.len(), expected)?;
        let input = Input::read(&mut r, false)?;
        let compiled = compile(
            &self.child.key,
            self.digest,
            &self.child.values(&outputs)?,
            &input,
            false,
        )
        .map_err(StepError::Prover)?;
        if !self.key.same_registration(&compiled.assembly.key) || compiled.query != self.query {
            return Err(StepError::BadStatement("SFQ1 registration drift"));
        }
        Ok((outputs, compiled))
    }

    pub fn prove(
        &self,
        expected: State,
        source: &[u8],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let (outputs, c) = self.assemble(expected, source)?;
        let proof = self
            .key
            .prove_values(&c.public, c.assembly.words, seed)
            .map_err(StepError::Prover)?;
        let mut w = Writer::new();
        w.tag(TAG);
        for row in &outputs[..outputs.len() - 1] {
            for &v in row {
                w.word(v);
            }
        }
        w.exts(&c.coords);
        w.part(&proof);
        Ok(w.finish())
    }

    pub fn verify_outputs(&self, expected: &[State], packet: &[u8]) -> Result<(), StepError> {
        let tip = *expected.last().ok_or(StepError::Codec)?;
        self.decide(tip, Some(expected), packet)
    }

    pub fn verify(&self, expected: State, packet: &[u8]) -> Result<(), StepError> {
        self.decide(expected, None, packet)
    }

    fn decide(
        &self,
        expected: State,
        required: Option<&[State]>,
        packet: &[u8],
    ) -> Result<(), StepError> {
        let mut r = Reader::new(packet);
        r.tag(TAG).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.child.graph.nodes.len(), expected)?;
        if required.is_some_and(|want| want != outputs) {
            return Err(StepError::BadStatement("unexpected graph outputs"));
        }
        let pins = self.child.values(&outputs)?;
        let coords = r.exts(self.query.len()).ok_or(StepError::Codec)?;
        let child = &self.child.key;
        let response = self
            .query
            .evaluate(&child.layout, &child.spec, self.digest, &pins, &coords)
            .map_err(StepError::Verifier)?;
        let (_, mut public) = packed_header(child, &self.digest, &pins);
        public.extend(pins);
        append_query(&mut public, &coords, response);
        self.key
            .verify_values(&public, r.rest())
            .map_err(StepError::Verifier)
    }
}

#[path = "cycle.rs"]
pub(super) mod cycle;
pub use cycle::{Accepted, Count, Cycle, Size};

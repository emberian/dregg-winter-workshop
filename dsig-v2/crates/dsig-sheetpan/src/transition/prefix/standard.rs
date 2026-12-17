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
        let mut wire = vec![0; GkrProof::encoded_len(Variant::TurboShake12, 8192)];
        wire[0] = Variant::TurboShake12.tag();
        wire[8] = 13;
        Ok(Self {
            kg: GkrProof::from_bytes(&wire).ok_or("Keccak shape")?,
            lookup: if child.pcs.bit_vars == 27 {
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
            unified: uni::dummy(&child.spec),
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
    state: [u64; 25],
    claim: Claim,
    calls: usize,
    taps: [usize; 3],
    residual: [BinExt; 2],
    alpha: BinExt,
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
    let compact = child.pcs.bit_vars == 27;
    let mut segments = successor::segments(13, true);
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
    if !matches!(phase, cycle::Phase::Plain) {
        if !compact {
            return Err("expected compact projected source".into());
        }
        segments.last_mut().unwrap().1 = 20;
        segments.extend(cycle::SEGMENTS);
        if matches!(
            phase,
            cycle::Phase::Base(_, _, true)
                | cycle::Phase::Step(cycle::Job {
                    wide_old: Some(_),
                    ..
                })
        ) {
            segments
                .iter_mut()
                .find(|(name, _)| *name == "counter")
                .unwrap()
                .1 = super::cycle_key_wide::VARS;
        }
        if matches!(
            phase,
            cycle::Phase::Base(_, Some(_), _) | cycle::Phase::Step(cycle::Job { ops: Some(_), .. })
        ) {
            segments.push(("work", super::cycle_work::VARS));
        }
    }
    let layout = Layout::new(&segments).map_err(reason)?;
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
        if let Some(old) = job.wide_old {
            super::cycle_key_wide::build(
                &layout,
                id("counter"),
                &job.base,
                &job.step,
                old,
                &mut words,
                &mut spec,
            )?;
        } else {
            cycle_key::build(
                &layout,
                id("counter"),
                &job.base,
                &job.step,
                job.count,
                &mut words,
                &mut spec,
            )?;
        }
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
    let kg = FoldedKeccak { seg: id("kg") };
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
    let alpha = read(&words[layout.word_range(main)], s.alpha_in);
    let (state, calls) = rec.checkpoint();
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
        state,
        &claim,
        &input.op,
        scope,
        layout,
        words,
        spec,
        Some(from),
        if step { Some(&mut append) } else { None },
    )?;
    match phase {
        cycle::Phase::Plain => {}
        cycle::Phase::Base(step, initial, wide) => {
            if let Some(initial) = initial {
                super::payment::base(
                    &assembly.key.layout,
                    main,
                    pins,
                    initial,
                    &mut assembly.words,
                    &mut assembly.key.spec,
                    &mut public,
                )?;
            }
            cycle::base_bind(&mut assembly, &mut public, &step, wide)?;
        }
        cycle::Phase::Step(job) => {
            if let Some(ops) = job.ops {
                super::payment::step(
                    &assembly.key.layout,
                    main,
                    pins,
                    ops,
                    &mut assembly.words,
                    &mut assembly.key.spec,
                    &mut public,
                    job.wide_old.is_some(),
                )?;
            }
            fold.unwrap().finish(&mut assembly, &mut public, job)?;
        }
    }
    Ok(Compiled {
        assembly,
        query,
        coords,
        public,
        state,
        claim,
        calls,
        taps,
        residual: [target, weight],
        alpha,
    })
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

    /// Compare the independently derived verifier state and table evaluation
    /// against a complete native execution. Neither proving nor verification
    /// depends on this diagnostic.
    pub fn check_wiring(&self, expected: State, source: &[u8]) -> Result<String, StepError> {
        let (outputs, c) = self.assemble(expected, source)?;
        let mut r = Reader::new(source);
        r.tag(MAGIC).ok_or(StepError::Codec)?;
        read_outputs(&mut r, outputs.len(), expected)?;
        let wire = r.rest();
        let (state, claim, _) = self
            .child
            .key
            .inspect(&self.child.values(&outputs)?, wire)
            .map_err(StepError::Verifier)?;
        if c.state != state || c.claim != claim {
            return Err(StepError::Verifier(format!(
                "differential: state={} point={} value={}",
                c.state == state,
                c.claim.0 == claim.0,
                c.claim.1 == claim.1
            )));
        }
        // Independent reference evaluation on the native transcript.
        // Compare both scalars before the inner equation, not just its result.
        let input = Input::read(&mut Reader::new(wire), false)?;
        let pins = self.child.values(&outputs)?;
        let child = &self.child.key;
        let mut native = BinTranscript::new(child.label());
        let mut sv = SlabVerifier::new_with_params(
            child.layout.clone(),
            &input.op.commitment,
            child.pcs.clone(),
            &child.statement(&pins),
            &mut native,
        )
        .map_err(|e| StepError::Verifier(reason(e)))?;
        sv.run(&child.keccak[0], &input.kg, &mut native)
            .map_err(|e| StepError::Verifier(reason(e)))?;
        sv.run(&child.lookup, &input.lookup, &mut native)
            .map_err(|e| StepError::Verifier(reason(e)))?;
        let prior: [Claim; 4] = sv.take_claims().try_into().map_err(|_| StepError::Codec)?;
        let co = UnifiedStepCo {
            spec: &child.spec,
            vk_digest: child.spec.spec_digest(),
            dynamic_values: &pins,
            prior_claims: &prior,
        };
        native.absorb_word(b"run", 2);
        let (target, weight) = co
            .verify_prefix(&child.layout, &input.unified, &mut native)
            .map_err(|e| StepError::Verifier(reason(e)))?;
        let reference =
            claims::subtract_prior(&prior, c.alpha, &claim.0, [target, weight(&claim.0)]);
        if reference != c.residual {
            return Err(StepError::Verifier(
                "projected target or weight mismatch".into(),
            ));
        }
        self.key
            .spec
            .check_witness(
                &Bits {
                    layout: &self.key.layout,
                    words: &c.assembly.words,
                },
                &c.public,
            )
            .map_err(StepError::Verifier)?;
        Ok(format!(
            "matched claim, state, target and weight, vars={} prefix_calls={} all_calls={} pins={} public_coords={} ranges={}",
            self.key.layout.bit_vars(),
            c.calls,
            self.key.spec.transcript.as_ref().unwrap().t_calls,
            c.public.len(),
            self.query.len(),
            self.key.spec.link_ranges.len()
        ))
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

    pub fn query_bytes(&self) -> usize {
        self.query.len() * 40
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

#[path = "ladder.rs"]
mod ladder;
pub use ladder::LayeredVerifier;

#[path = "cycle.rs"]
pub(super) mod cycle;
pub use cycle::Cycle;

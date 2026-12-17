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
    successor::{self, Scope},
};

const TAG: &[u8; 4] = b"SFQ1";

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
                // The tuple lookup of the child's own arena and reads:
                // k address bits and 2^n rows, nine columns beside them.
                let width = |name: &str| {
                    let seg = child.layout.id(name).ok_or("child lookup segments")?;
                    Ok::<_, String>(child.layout.segment(seg).vars - 9)
                };
                let (k, n) = (width("tuples")?, width("reads")?);
                SelfShoutProof {
                    read: z,
                    k_rounds: vec![vec![z; 2]; k],
                    t_val: z,
                    e_val: z,
                    prod_rounds: vec![vec![z; k + 1]; n],
                    prod_finals: vec![z; k],
                    one_hot: None,
                    lin_rounds: vec![vec![z; 2]; 9 + n],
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

/// One child a key verifies: its registered key, the digest it is
/// verified under, its statement words and its proof.
struct Child<'a> {
    key: &'a Key,
    digest: [u8; 50],
    pins: &'a [u64],
    input: &'a Input,
}

fn compile(
    child: &Key,
    digest: [u8; 50],
    pins: &[u64],
    input: &Input,
    registration: bool,
    size: cycle::Size,
) -> Result<Compiled, String> {
    compile_sized(
        &[Child {
            key: child,
            digest,
            pins,
            input,
        }],
        registration,
        cycle::Phase::Plain,
        size,
    )
}

// The keys of a cycle take their table from the registered programs.
fn compile_mode(
    children: &[Child<'_>],
    registration: bool,
    phase: cycle::Phase<'_>,
) -> Result<Compiled, String> {
    compile_sized(children, registration, phase, cycle::Size::Compact)
}

// What the prefix verifier of one child leaves for its opening and for
// the enclosing key.
struct Verified<'a> {
    ports: uni::Ports,
    query: Query,
    taps: [usize; 3],
    coords: Vec<BinExt>,
    public: Vec<u64>,
    fold: Option<cycle::Fold<'a>>,
    main: SegId,
    root: (SegId, usize),
}

/// The verifier of every child in `children`, one per child slot, and
/// what `phase` adds: nothing, the first state of a cycle, or one
/// application of a registered program with the line folds. The
/// children's transcripts share the Keccak segment: the first child's
/// stream, then for each further child a new duplex with its stream, then
/// the folds. Every child has the same parameters. `size` is the table of
/// a key outside a cycle: 27 variables, or 28 in the shape of a tree's
/// children (16,384 Keccak rows and the two-block codeword arena, of
/// which it fills one block), so that the leaf of a tree verifies it as
/// it would any child.
fn compile_sized(
    children: &[Child<'_>],
    registration: bool,
    phase: cycle::Phase<'_>,
    size: cycle::Size,
) -> Result<Compiled, String> {
    let first = children.first().ok_or("a verifier needs a child")?;
    let pcs = &first.key.pcs;
    let compact = matches!(pcs.bit_vars, 27 | 28);
    let node = match phase {
        cycle::Phase::Node(job) => Some(job),
        _ => None,
    };
    // Two children are verified by the two keys of a tree whose gates
    // have two child slots.
    let pair = |job: cycle::Job<'_>| {
        matches!(job.gate(), cycle_key::Gate::Join | cycle_key::Gate::Shared)
    };
    if (children.len() > 1 && !node.is_some_and(pair))
        || children
            .iter()
            .any(|c| c.key.pcs != *pcs || c.pins.len() != first.pins.len())
    {
        return Err("children of one key share its parameters".into());
    }
    let layout = if let Some(programs) = phase.programs() {
        if !compact {
            return Err("expected compact projected source".into());
        }
        cycle_layout(programs, pcs.bit_vars)?
    } else {
        let header = packed_header(first.key, &first.digest, first.pins).1.len();
        let wide = size == cycle::Size::Wide;
        let mut segments = successor::segments(13, if wide { 26 } else { 25 });
        if wide {
            for (name, width) in &mut segments {
                if matches!(*name, "tuples" | "reads") {
                    *width += 1;
                }
            }
            segments.push((successor::COEFFS, 20));
        }
        segments.extend([
            ("kg", SEGMENT_VARS),
            (
                "ss",
                if compact {
                    tuples::segment_vars(13, 7)
                } else {
                    ss::SEGMENT_VARS
                },
            ),
            ("main", uni::SEGMENT_VARS),
            ("claims", claims::VARS),
            (
                "header",
                6 + (header + 6 + if compact { first.pins.len() } else { 0 })
                    .next_power_of_two()
                    .ilog2() as usize,
            ),
        ]);
        let mut layout = Layout::new(&segments).map_err(reason)?;
        if wide && layout.bit_vars() < 28 {
            segments.push(("spare", 27));
            layout = Layout::new(&segments).map_err(reason)?;
        }
        if layout.bit_vars() != if wide { 28 } else { 27 } {
            return Err("projected verifier segments exceed the table".into());
        }
        layout
    };
    let mut words = vec![0; layout.words()];
    let mut spec = opening::empty();
    if let Some(job) = node {
        cycle_key::build(
            &layout,
            layout.id("counter").ok_or("missing counter segment")?,
            job.gate(),
            &job.base,
            &job.step,
            &job.join,
            &job.shared,
            job.children,
            &mut words,
            &mut spec,
        )?;
    }
    let mut tape: Option<TranscriptRecorder> = None;
    let mut dst = vec![];
    let mut verified = vec![];
    let mut opened = vec![];
    for (slot, child) in children.iter().enumerate() {
        let mut rec = match tape.take() {
            Some(mut rec) => {
                rec.restart(child.key.label());
                rec
            }
            None => TranscriptRecorder::new(child.key.label()),
        };
        let v = verify_child(
            &layout,
            slot,
            child,
            registration,
            phase,
            &mut rec,
            &mut dst,
            &mut words,
            &mut spec,
        )?;
        opened.push(successor::record(
            pcs,
            &child.input.op,
            &layout,
            slot,
            &mut rec,
            &mut dst,
            &mut words,
            &mut spec,
        )?);
        verified.push(v);
        tape = Some(rec);
    }
    let mut rec = tape.ok_or("a verifier needs a child")?;
    let mut folds: Vec<_> = verified.iter_mut().filter_map(|v| v.fold.take()).collect();
    let merge = match node {
        Some(job) => cycle::close(job, &layout, &mut folds, &mut rec, &mut dst)?,
        None => None,
    };
    successor::seal(pcs, &layout, rec, &dst, &opened, &mut words, &mut spec)?;
    let scope = if registration {
        Scope::Register
    } else {
        Scope::Authenticate
    };
    let mut read = vec![];
    for (slot, ((child, v), opened)) in children.iter().zip(&verified).zip(&opened).enumerate() {
        read.push(successor::wire(
            pcs,
            &(v.ports.point.clone(), v.ports.value),
            &child.input.op,
            scope,
            &layout,
            slot,
            opened,
            v.root,
            (v.main, v.ports.point_word, v.ports.value_word),
            &mut words,
            &mut spec,
        )?);
    }
    let mut assembly = successor::finish(pcs, layout, words, spec, &read)?;
    if verified.iter().any(|v| v.query != verified[0].query || v.taps != verified[0].taps) {
        return Err("children are read by different fresh queries".into());
    }
    let Verified {
        query,
        taps,
        coords,
        mut public,
        main,
        ..
    } = verified.swap_remove(0);
    let pins = first.pins;
    match phase {
        cycle::Phase::Plain => {}
        cycle::Phase::Base(step, work) => {
            super::work::base(
                &assembly.key.layout,
                main,
                work.programs.step,
                work.start,
                work.tip_pin,
                pins,
                &mut assembly.words,
                &mut assembly.key.spec,
                &mut public,
            )?;
            let tree = work.tree.as_ref().map(|[join, shared]| [join, shared]);
            cycle::base_bind(&mut assembly, &mut public, &step, tree)?;
        }
        cycle::Phase::Node(job) => {
            let program = job.program();
            let at = pins
                .len()
                .checked_sub(job.form().extra() + program.statement_words())
                .ok_or("work pins")?;
            let layout = &assembly.key.layout;
            let tree = layout.id("tree").ok_or("missing tree segment")?;
            let rows = wrap::rows(layout, tree, pcs)?;
            if let [left, right] = children {
                let id = |slot: usize| layout.id(successor::SLOTS[slot].main);
                let mains = [id(0), id(1)].map(|m| m.ok_or("missing unified segment"));
                // Before the work words of each child lies its anchor.
                cycle::one_anchor(&mut assembly.key.spec, mains[0]?, mains[1]?, at);
                super::work::join(
                    layout,
                    [(mains[0]?, left.pins), (mains[1]?, right.pins)],
                    program,
                    job.witness,
                    rows,
                    at,
                    &mut assembly.words,
                    &mut assembly.key.spec,
                    &mut public,
                )?;
            } else {
                super::work::step(
                    layout,
                    main,
                    program,
                    job.witness,
                    rows,
                    pins,
                    at,
                    &mut assembly.words,
                    &mut assembly.key.spec,
                    &mut public,
                )?;
            }
            cycle::publish(job, folds, merge, &mut assembly, &mut public)?;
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

// The prefix verifier of the child in slot `slot`, recorded on `rec`,
// which stands at the start of that child's duplex: its statement, its
// Keccak, lookup and unified arguments, and in a Step or Join the child's
// line fold.
#[allow(clippy::too_many_arguments)]
fn verify_child<'a>(
    layout: &Layout,
    slot: usize,
    child: &Child<'_>,
    registration: bool,
    phase: cycle::Phase<'a>,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<crate::transcript_tape::SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Verified<'a>, String> {
    let Child {
        key: child,
        digest,
        pins,
        input,
    } = *child;
    let names = successor::SLOTS.get(slot).ok_or("no such child slot")?;
    let exposed = spec.dynamic_positions.len();
    let (size, mut public) = packed_header(child, &digest, pins);
    let header = public.len();
    let compact = matches!(child.pcs.bit_vars, 27 | 28);
    let id = |s: &str| layout.id(s).ok_or_else(|| format!("missing {s} segment"));
    let node = match phase {
        cycle::Phase::Node(job) => Some(job),
        _ => None,
    };
    rec.absorb_const_words(&child.pcs.descriptor_words());
    rec.absorb_const_words(&child.layout.descriptor_words());
    rec.absorb_const_count(size);
    let h = id(names.header)?;
    let main = id(names.main)?;
    let aux = id(names.claims)?;
    let first = layout.word_range(h).start;

    words[first..first + header].copy_from_slice(&public);
    if let Some(job) = node {
        let chosen = job
            .gate()
            .slots()
            .get(slot)
            .ok_or("no such child of the gate")?
            .selected;
        dynamic_header::record(layout, h, main, chosen, &public, pins, rec, words, spec)?;
        public.clear();
    } else if compact {
        rec.absorb_const_words(&public[..7]);
        rec.absorb_witness_words(h, 7, &public[7..]);
        bind_header(layout, h, main, &digest, pins, words, spec)?;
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
        id(names.kg)?,
        child.keccak.first().ok_or("child Keccak")?.instances,
    )?;
    kg.record(rec, dst, &input.kg, &mut words[layout.word_range(kg.seg)])?;
    spec.binext_regions.extend(kg.regions());
    spec.link_ranges.extend(kg.links());
    rec.absorb_const_word(1);
    let prior = if compact {
        let (arena, queries) = (
            child.layout.id("tuples").ok_or("child codeword arena")?,
            child.layout.id("reads").ok_or("child reads")?,
        );
        // The widths of the child's own lookup: its arena holds eight
        // words per tuple and its reads eight words per row.
        let shout = tuples::TupleLookup::new(
            id(names.ss)?,
            arena,
            queries,
            child.layout.segment(arena).vars - 9,
            child.layout.segment(queries).vars - 9,
        );
        shout.record(
            rec,
            dst,
            &input.lookup,
            &mut words[layout.word_range(shout.seg)],
        )?;
        spec.binext_regions.extend(shout.regions());
        claims::prepare_tuple(layout, main, &child.layout, &kg, &shout, words, spec)?
    } else {
        let shout = ss::StandardLookup {
            seg: id(names.ss)?,
            arena: child.layout.id("cw").unwrap(),
            queries: child.layout.id("reads").unwrap(),
        };
        shout.record(
            rec,
            dst,
            &input.lookup,
            &mut words[layout.word_range(shout.seg)],
        )?;
        spec.binext_regions.extend(shout.regions());

        claims::prepare(layout, main, &child.layout, &kg, &shout, words, spec)?
    };
    rec.absorb_const_word(2);
    let proof = &input.unified;
    let ports = if let Some(job) = node {
        uni::record_dynamic(
            layout,
            main,
            &child.spec,
            pins,
            &prior,
            proof,
            rec,
            dst,
            words,
            spec,
            &digest,
            job.gate().slots()[slot].selected,
        )?
    } else {
        uni::record(
            layout,
            main,
            &child.spec,
            pins,
            &prior,
            proof,
            rec,
            dst,
            words,
            spec,
        )?
    };
    public.extend_from_slice(pins);
    let s = &ports.slots;
    if !compact {
        standard_bs::finish(layout, main, s, words, spec)?;
    }
    standard_fft::finish(
        layout,
        main,
        s,
        child.spec.fft_gkr.as_ref().ok_or("missing child FFT")?,
        words,
        spec,
    )?;
    let query = Query::new(s);
    let taps = if compact {
        cycle::indices(&query, s)
    } else {
        [0; 3]
    };
    let mut fold = None;
    let (coords, [correction, weight]) = if let Some(job) = node {
        let seat = cycle::Seat {
            main,
            claims: aux,
            pin: id(names.pin)?,
            line: id(names.line)?,
        };
        let work = cycle::prepare(
            layout,
            seat,
            slot,
            words,
            spec,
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
        let coords = query.pin(layout, main, words, spec);
        let [correction, weight] = if registration {
            [BinExt::ZERO; 2]
        } else {
            query.evaluate(&child.layout, &child.spec, digest, pins, &coords)?
        };
        (coords, [correction, weight])
    };
    let target = standard_target::finish(layout, main, aux, s, correction, words, spec)?;
    claims::finish(
        layout,
        main,
        aux,
        s,
        proof,
        &child.spec,
        [target, weight],
        words,
        spec,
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
    if slot != 0 {
        // Only the first child's statement positions become this key's
        // statement. A further child's words stay internal: its head is
        // linked to the gate, its carry to its line segment, and its
        // state and digest to the join program.
        spec.dynamic_positions.truncate(exposed);
    }
    Ok(Verified {
        ports,
        query,
        taps,
        coords,
        public,
        fold,
        main,
        root: (h, header),
    })
}

/// The segments of every key of a cycle registration whose tables have
/// `vars` variables. A chain has the compact verifier of one child, the
/// counter, line and pin gates, and the program. A tree has that twice
/// over one Keccak segment, one codeword arena of two blocks with its
/// reads, the coefficients both transforms start from, a third line
/// segment and both programs. The Keccak segment is a quarter of the
/// table. A 28-variable table that these do not fill is completed by a
/// segment no equation reads.
fn cycle_layout(programs: cycle::Programs<'_>, vars: usize) -> Result<Layout, String> {
    if !matches!(vars, 27 | 28) {
        return Err("unsupported cycle table width".into());
    }
    let form = programs.form();
    let d = 13;
    let ss = if form.tree {
        tuples::segment_vars(d + 1, 8)
    } else {
        tuples::segment_vars(d, 7)
    };
    let mut segments = successor::segments(d, vars - 2);
    if form.tree {
        if vars != 28 {
            return Err("a tree registration is 28 variables".into());
        }
        // One more address bit and twice the reads.
        for (name, width) in &mut segments {
            match *name {
                "tuples" | "reads" => *width += 1,
                _ => {}
            }
        }
    }
    let counter = form.step().vars();
    segments.extend([
        ("kg", SEGMENT_VARS),
        ("ss", ss),
        ("main", uni::SEGMENT_VARS),
        ("claims", claims::VARS),
        ("header", 20),
        ("counter", counter),
        ("line", line_gate::VARS),
        ("pin", pin_gate::VARS),
        ("work", programs.step.vars()),
    ]);
    if let Some(join) = programs.join {
        let n = &successor::SLOTS[1];
        segments.extend([
            (successor::COEFFS, 20),
            (n.tape, 21),
            (n.data, 22),
            (n.mle, 22),
            (n.route, 18),
            (n.branches, 20),
            (n.affine, 24),
            (n.twiddles, 18),
            (n.kg, SEGMENT_VARS),
            (n.ss, ss),
            (n.main, uni::SEGMENT_VARS),
            (n.claims, claims::VARS),
            (n.header, 20),
            (n.pin, pin_gate::VARS),
            (n.line, line_gate::VARS),
            (cycle::MERGE, line_gate::VARS),
            ("join", join.vars()),
        ]);
    }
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
    size: cycle::Size,
}
impl<'a> Graph<'a> {
    /// Register the whole proof-dependent verifier, before seeing a child.
    pub fn register_projected(&self) -> Result<ProjectedVerifier<'_, 'a>, StepError> {
        self.register_projected_sized(cycle::Size::Compact)
    }

    /// [`Self::register_projected`] over a table of the given size. The
    /// wide key is the anchor a tree registration starts from: it has the
    /// table of that tree's keys.
    pub fn register_projected_sized(
        &self,
        size: cycle::Size,
    ) -> Result<ProjectedVerifier<'_, 'a>, StepError> {
        let child = self.register_folded()?;
        let blank = vec![[0; 4]; self.nodes.len()];
        let pins = child.values(&blank)?;
        let dummy = Input::dummy(&child.key).map_err(StepError::Verifier)?;
        let digest = child.key.spec.spec_digest();
        let compiled =
            compile(&child.key, digest, &pins, &dummy, true, size).map_err(StepError::Verifier)?;
        Ok(ProjectedVerifier {
            child,
            key: compiled.assembly.key,
            query: compiled.query,
            digest,
            size,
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
            self.size,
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
pub use cycle::{Accepted, Count, Cycle, Held, Size};

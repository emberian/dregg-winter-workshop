//! The compiled verifier of a cycle key: for each child, its statement,
//! its Keccak, lookup and unified arguments and its opening, then the
//! application of the key's program and the line folds.
use super::tuple_lookup as tuples;
use super::*;
use super::{query::Query, standard_claims as claims, standard_unified as uni};
use crate::keccak_gkr::packed::FoldedKeccak;
use dsig_binfield::pcs::forest::ForestProof;
use wrap::{
    opening::Key,
    successor::{self, Scope},
};

struct Input {
    kg: GkrProof,
    lookup: SelfShoutProof,
    unified: UnifiedStepProof,
    /// The root of the child's table.
    root: [u8; 48],
    /// The child's own opening. A held child has none: its table is
    /// opened together with its siblings'.
    op: Option<SlabOpening>,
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
            lookup: {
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
            },
            unified: uni::dummy(&child.spec, child.layout.bit_vars())?,
            root: [0; 48],
            op: Some(successor::dummy(&child.pcs)),
        })
    }
    fn read(r: &mut Reader<'_>) -> Result<Self, StepError> {
        r.tag(b"SFP1").ok_or(StepError::Codec)?;
        let kg = GkrProof::from_bytes(part(r)?).ok_or(StepError::Codec)?;
        let lookup = SelfShoutProof::from_bytes(part(r)?).ok_or(StepError::Codec)?;
        let unified = UnifiedStepProof::from_bytes(part(r)?).ok_or(StepError::Codec)?;
        let op = SlabOpening::from_bytes(part(r)?).ok_or(StepError::Codec)?;
        if !r.rest().is_empty() {
            return Err(StepError::Codec);
        }
        Ok(Self {
            kg,
            lookup,
            unified,
            root: op.commitment.root,
            op: Some(op),
        })
    }
    // A held node as a child: its coprocessor proofs and its root.
    fn held(node: &opening::Held) -> Result<Self, StepError> {
        let (parts, root) = node.evidence();
        let [kg, lookup, unified] = parts else {
            return Err(StepError::Codec);
        };
        if !node.single() {
            return Err(StepError::BadStatement("a held child leaves one claim"));
        }
        Ok(Self {
            kg: GkrProof::from_bytes(kg).ok_or(StepError::Codec)?,
            lookup: SelfShoutProof::from_bytes(lookup).ok_or(StepError::Codec)?,
            unified: UnifiedStepProof::from_bytes(unified).ok_or(StepError::Codec)?,
            root,
            op: None,
        })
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

struct Compiled {
    assembly: successor::Assembly,
    query: Query,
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

// What the prefix verifier of one child leaves for its opening and for
// the enclosing key.
struct Verified {
    ports: uni::Ports,
    query: Query,
    taps: [usize; 3],
    public: Vec<u64>,
    main: SegId,
    root: (SegId, usize),
}

/// The key `job` describes: the verifier of every child in `children`, one
/// per child slot, then one application of a registered program with the
/// line folds. The children's transcripts share the Keccak segment: the
/// first child's stream, then for each further child a new duplex with its
/// stream, then the folds. Every child has the same parameters.
///
/// The fourth key of a tree (`Gate::Shared`) verifies `pool`, one opening
/// of every child's table, in place of an opening per child: each child's
/// prefix verifier on its own duplex, then the opening's stream on a
/// duplex that starts from every child's last state, which the folds
/// continue. Every other key takes no `pool` and each child's own opening.
fn compile_mode(
    children: &[Child<'_>],
    pool: Option<&ForestProof>,
    registration: bool,
    job: cycle::Job<'_>,
) -> Result<Compiled, String> {
    let first = children.first().ok_or("a verifier needs a child")?;
    let pcs = &first.key.pcs;
    // A key verifies as many children as its gate has slots.
    if children.len() != job.gate().slots().len()
        || children
            .iter()
            .any(|c| c.key.pcs != *pcs || c.pins.len() != first.pins.len())
    {
        return Err("children of one key share its parameters".into());
    }
    if pool.is_some() != matches!(job.gate(), cycle_key::Gate::Shared(_)) {
        return Err("the fourth key, and no other, verifies one opening of its children".into());
    }
    let layout = cycle_layout(job.programs, pcs.bit_vars)?;
    let mut words = vec![0; layout.words()];
    let mut spec = opening::empty();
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
    let mut tape: Option<TranscriptRecorder> = None;
    let mut dst = vec![];
    let mut verified = vec![];
    let mut folds = vec![];
    let mut opened = vec![];
    let mut anchors = vec![];
    for (slot, child) in children.iter().enumerate() {
        let mut rec = match tape.take() {
            Some(mut rec) => {
                rec.restart(child.key.label());
                rec
            }
            None => TranscriptRecorder::new(child.key.label()),
        };
        let (v, fold) = verify_child(
            &layout,
            slot,
            child,
            registration,
            job,
            &mut rec,
            &mut dst,
            &mut words,
            &mut spec,
        )?;
        match (pool, &child.input.op) {
            (None, Some(op)) => opened.push(successor::record(
                pcs,
                op,
                &layout,
                slot,
                &mut rec,
                &mut dst,
                &mut words,
                &mut spec,
            )?),
            (Some(_), _) => anchors.push(successor::anchor(
                pcs,
                &child.input.root,
                &layout,
                slot,
                &mut rec,
                &mut words,
                &mut spec,
            )?),
            (None, None) => return Err("a child without an opening".into()),
        }
        verified.push(v);
        folds.push(fold);
        tape = Some(rec);
    }
    let mut rec = tape.ok_or("a verifier needs a child")?;
    let pooled = match pool {
        Some(proof) => Some(successor::record_pool(
            pcs,
            proof,
            opening::BUNDLE,
            &layout,
            anchors,
            &mut rec,
            &mut dst,
            &mut words,
            &mut spec,
        )?),
        None => None,
    };
    // The one opening's duplex absorbed every child's last state. With an
    // opening per child, the folds continue the last child's duplex and
    // absorb the earlier children's.
    let earlier: Vec<_> = match &pooled {
        Some(_) => vec![],
        None => opened[..opened.len() - 1]
            .iter()
            .map(successor::Recorded::prefix_state)
            .collect(),
    };
    let merges = cycle::close(job, &layout, &mut folds, &earlier, &mut rec, &mut dst)?;
    let starts: Vec<_> = match &pooled {
        Some(pooled) => pooled.anchors(),
        None => opened.iter().map(successor::Recorded::anchor).collect(),
    };
    successor::seal(pcs, &layout, rec, &dst, &starts, &mut words, &mut spec)?;
    let scope = if registration {
        Scope::Register
    } else {
        Scope::Authenticate
    };
    let mut read = vec![];
    if let (Some(pooled), Some(proof)) = (&pooled, pool) {
        let claims: Vec<_> = verified
            .iter()
            .map(|v| (v.ports.point.clone(), v.ports.value))
            .collect();
        let roots: Vec<_> = verified.iter().map(|v| v.root).collect();
        let mains: Vec<_> = verified
            .iter()
            .map(|v| (v.main, v.ports.point_word, v.ports.value_word))
            .collect();
        read.push(successor::wire_pool(
            pcs, &claims, proof, scope, &layout, pooled, &roots, &mains, &mut words, &mut spec,
        )?);
    }
    for (slot, ((child, v), opened)) in children.iter().zip(&verified).zip(&opened).enumerate() {
        let op = child.input.op.as_ref().ok_or("a child without an opening")?;
        read.push(successor::wire(
            pcs,
            &(v.ports.point.clone(), v.ports.value),
            op,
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
        mut public,
        main,
        ..
    } = verified.swap_remove(0);
    let pins = first.pins;
    let program = job.program();
    let at = pins
        .len()
        .checked_sub(job.form().extra() + program.statement_words())
        .ok_or("work pins")?;
    let layout = &assembly.key.layout;
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    let rows = wrap::rows(layout, tree, pcs)?;
    if children.len() > 1 {
        let mut joined = Vec::with_capacity(children.len());
        for (names, child) in successor::SLOTS.iter().zip(children) {
            let main = layout.id(names.main).ok_or("missing unified segment")?;
            joined.push((main, child.pins));
        }
        super::work::join(
            layout,
            &joined,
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
    cycle::publish(job, folds, merges, &mut assembly, &mut public)?;
    Ok(Compiled {
        assembly,
        query,
        public,
        taps,
    })
}

// The prefix verifier of the child in slot `slot`, recorded on `rec`,
// which stands at the start of that child's duplex: its statement, its
// Keccak, lookup and unified arguments, and the child's line fold.
#[allow(clippy::too_many_arguments)]
fn verify_child<'a>(
    layout: &Layout,
    slot: usize,
    child: &Child<'_>,
    registration: bool,
    job: cycle::Job<'a>,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<crate::transcript_tape::SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(Verified, cycle::Fold<'a>), String> {
    let Child {
        key: child,
        digest,
        pins,
        input,
    } = *child;
    let names = successor::SLOTS.get(slot).ok_or("no such child slot")?;
    let chosen = job
        .gate()
        .slots()
        .get(slot)
        .ok_or("no such child of the gate")?
        .selected;
    let exposed = spec.dynamic_positions.len();
    let (size, public) = packed_header(child, &digest, pins);
    let header = public.len();
    let id = |s: &str| layout.id(s).ok_or_else(|| format!("missing {s} segment"));
    rec.absorb_const_words(&child.pcs.descriptor_words());
    rec.absorb_const_words(&child.layout.descriptor_words());
    rec.absorb_const_count(size);
    let h = id(names.header)?;
    let main = id(names.main)?;
    let aux = id(names.claims)?;
    let first = layout.word_range(h).start;

    words[first..first + header].copy_from_slice(&public);
    dynamic_header::record(layout, h, main, chosen, &public, pins, rec, words, spec)?;
    for (i, w) in input.root.chunks_exact(8).enumerate() {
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
    let (arena, queries) = (
        child.layout.id("tuples").ok_or("child codeword arena")?,
        child.layout.id("reads").ok_or("child reads")?,
    );
    // The widths of the child's own lookup: its arena holds eight words
    // per tuple and its reads eight words per row.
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
    let prior = claims::prepare_tuple(layout, main, &child.layout, &kg, &shout, words, spec)?;
    rec.absorb_const_word(2);
    let proof = &input.unified;
    let ports = uni::record_dynamic(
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
        chosen,
    )?;
    let s = &ports.slots;
    standard_fft::finish(
        layout,
        main,
        s,
        child.spec.fft_gkr.as_ref().ok_or("missing child FFT")?,
        words,
        spec,
    )?;
    let query = Query::new(s);
    let taps = cycle::indices(&query, s);
    let seat = cycle::Seat {
        main,
        claims: aux,
        pin: id(names.pin)?,
        line: id(names.line)?,
    };
    let fold = cycle::prepare(
        layout,
        seat,
        slot,
        words,
        spec,
        job,
        pins,
        &query,
        s,
        registration,
    )?;
    let [correction, weight] = fold.responses;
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
    if slot != 0 {
        // Only the first child's statement positions become this key's
        // statement. A further child's words stay internal: its head is
        // linked to the gate, its carry to its line segment, and its
        // state and digest to the join program.
        spec.dynamic_positions.truncate(exposed);
    }
    let verified = Verified {
        ports,
        query,
        taps,
        public: pins.to_vec(),
        main,
        root: (h, header),
    };
    Ok((verified, fold))
}

/// The segments of every key of a cycle registration whose tables have
/// `vars` variables. A chain has the compact verifier of one child, the
/// counter, line and pin gates, and the program. A tree has a second
/// child slot of the same segments over the one Keccak segment, one
/// codeword arena of two blocks with its reads, the coefficients both
/// transforms start from, and both programs. Its fourth key takes
/// `programs.fan()` children: each child past the second has a slot of the
/// prefix verifier's segments and of the narrower opening segments of one
/// table among several (`successor::Names`), and each child past the first
/// a merge line. The Keccak segment is a quarter of the table. A
/// 28-variable table that these do not fill is completed by a segment no
/// equation reads.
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
    let fan = programs.fan();
    let counter = cycle_key::counter_vars(form.tree.then_some(fan));
    let claims = claims::vars(fan);
    // Every key of the registration has a statement of the same length.
    let header = dynamic_header::vars(programs.step.statement_words() + form.extra());
    segments.extend([
        ("kg", SEGMENT_VARS),
        ("ss", ss),
        ("main", uni::SEGMENT_VARS),
        ("claims", claims),
        ("header", header),
        ("counter", counter),
        ("line", line_gate::VARS),
        ("pin", pin_gate::VARS),
        ("work", programs.step.vars()),
    ]);
    if let Some(comb) = programs.shared {
        segments.push((successor::COEFFS, 20));
        for (slot, n) in successor::SLOTS.iter().enumerate().take(fan).skip(1) {
            // The second slot holds a whole opening, which the Join key
            // verifies. A further slot holds one table of the fourth
            // key's one opening: the upper half of a data segment, the
            // first tree's paths, and its fibers in lanes of half the
            // slots, at the first slot's fold coordinates.
            let whole = slot == 1;
            segments.extend([
                (n.tape, 20),
                (n.data, if whole { 22 } else { 21 }),
                (n.mle, 22),
                (n.route, 18),
                (n.branches, if whole { 20 } else { 19 }),
                (n.affine, if whole { 24 } else { 23 }),
            ]);
            if whole {
                segments.push((n.twiddles, 18));
            }
            segments.extend([
                (n.kg, SEGMENT_VARS),
                (n.ss, ss),
                (n.main, uni::SEGMENT_VARS),
                (n.claims, claims),
                (n.header, header),
                (n.pin, pin_gate::VARS),
                (n.line, line_gate::VARS),
            ]);
        }
        for &merge in cycle::MERGES.iter().take(fan - 1) {
            segments.push((merge, line_gate::VARS));
        }
        // The Join key applies the join program once in the segment of
        // the fourth key's applications.
        segments.push(("join", comb.vars()));
    }
    // A verified leaf's recorded rows and its carry piece's constants
    // (`cycle::leaf_rows`), carried by every key of the registration.
    if let Some(v) = programs.leaf_rows {
        segments.push((cycle::leaf_rows::SEGMENT, v));
        segments.push((cycle::leaf_rows::CONSTS, cycle::leaf_rows::CONST_VARS));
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

#[path = "cycle.rs"]
pub(super) mod cycle;
pub use cycle::{Accepted, Coord, Count, Cycle, Deferred, Held, Recorded, Size};

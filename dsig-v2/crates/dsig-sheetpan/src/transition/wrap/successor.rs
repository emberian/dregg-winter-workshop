//! Assemble the in-circuit verifier of Slab openings: transcript tape,
//! sumcheck, authenticated Merkle paths and fold arithmetic. A key
//! verifies one opening per child slot, in four phases: `record` each
//! opening's stream on the one tape, `seal` the tape after the key's own
//! tail, `wire` each opening's sumcheck, reads and paths, and `finish`
//! with the one transform and lookup over every slot's final codeword.
use super::{
    opening::{Key, Protocol},
    sumcheck, transcript,
};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::fft_gkr::{Radix4FftGkrSpec, eval_additive_fft_layers};
use crate::structured::{LinkRangeRule, StructWordLin as L, StructWordRegion, StructWordTerm as T};
use dsig_binfield::{BinExt as E, BinPcsParams};
use dsig_slab::{
    Claim, KeccakCo, Layout, SelfShoutCo, ShoutDigitBase, SlabOpening, keccak::Variant,
    word_ops::ShiftOp,
};

pub(in crate::transition::join) struct Assembly {
    pub(in crate::transition::join) key: Key,
    pub(in crate::transition::join) words: Vec<u64>,
}

fn why(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

pub(in crate::transition::join) fn dummy(params: &BinPcsParams) -> SlabOpening {
    let (mut op, _) = Key::dummy();
    op.pcs
        .inner_roots
        .resize(params.fold_schedule.len() - 1, [0; 48]);
    op.pcs.openings.clear();
    op.pcs.sumcheck.resize(params.word_vars, [E::ZERO; 2]);
    op.pcs
        .final_coeffs
        .resize((1 << params.final_vars) + 1, E::ZERO);
    op.pcs.fold_terms.resize(params.total_folds(), [E::ZERO; 2]);
    op
}

#[derive(Clone, Copy, PartialEq)]
pub(in crate::transition::join) enum Scope {
    Register,
    Authenticate,
}

/// The segments of one child slot's verifier: the opening's, then the
/// prefix verifier's and the fold's. The first slot keeps the bare names.
/// The Keccak segment `tree`, the codeword arena `tuples` and its `reads`
/// are shared by every slot.
pub(in crate::transition::join) struct Names {
    pub tape: &'static str,
    pub data: &'static str,
    pub mle: &'static str,
    pub route: &'static str,
    pub branches: &'static str,
    pub affine: &'static str,
    pub twiddles: &'static str,
    pub kg: &'static str,
    pub ss: &'static str,
    pub main: &'static str,
    pub claims: &'static str,
    pub header: &'static str,
    pub pin: &'static str,
    pub line: &'static str,
}

pub(in crate::transition::join) const SLOTS: [Names; 2] = [
    Names {
        tape: "tape",
        data: "data",
        mle: "mle",
        route: "route",
        branches: "branches",
        affine: "affine",
        twiddles: "twiddles",
        kg: "kg",
        ss: "ss",
        main: "main",
        claims: "claims",
        header: "header",
        pin: "pin",
        line: "line",
    },
    Names {
        tape: "tape1",
        data: "data1",
        mle: "mle1",
        route: "route1",
        branches: "branches1",
        affine: "affine1",
        twiddles: "twiddles1",
        kg: "kg1",
        ss: "ss1",
        main: "main1",
        claims: "claims1",
        header: "header1",
        pin: "pin1",
        line: "line1",
    },
];

/// The unified segment of a second child slot. A layout that has it
/// reserves Keccak rows for two openings.
pub(in crate::transition::join) const SECOND: &str = SLOTS[1].main;

/// The final coefficients of every slot, one 1,024-slot block each, in a
/// layout whose keys verify two children. The transform to the shared
/// arena reads them here.
pub(in crate::transition::join) const COEFFS: &str = "coeffs";

/// The segments of one opening verifier beside a Keccak segment of
/// `tree` variables: 25 for 8,192 instances, 26 for 16,384.
pub(in crate::transition::join) fn segments(d: usize, tree: usize) -> Vec<(&'static str, usize)> {
    let mut segments = vec![
        ("tree", tree),
        ("tape", 21),
        ("data", 22),
        ("mle", 22),
        ("tuples", d + 9),
        ("reads", 16),
    ];
    segments.extend(super::authenticated::SEGMENTS);
    segments
}

/// One opening after its stream is recorded: the transcript ports, the
/// calls before the stream, and the opening's own pins.
pub(in crate::transition::join) struct Recorded {
    open: (transcript::Ports, usize),
    pins: Vec<usize>,
}

/// The final codeword of one verified opening, its reads of it and the
/// draws that address them.
pub(in crate::transition::join) struct Read {
    code: Vec<E>,
    queries: Vec<(usize, [u64; 5])>,
    raw: Vec<u64>,
}

impl Recorded {
    /// The segment, word and value of the 25-word state the prefix
    /// verifier of this slot's child ended in. The opening circuit holds
    /// it linked to the Keccak rows.
    pub(in crate::transition::join) fn prefix_state(&self) -> (dsig_slab::SegId, usize, &[u64]) {
        let ports = &self.open.0;
        (ports.seg, ports.state_word, &ports.pins[..25])
    }
}

fn limbs(v: &E) -> [u64; 5] {
    v.0.map(|x| x.0)
}

/// Record the stream of the opening in child slot `slot` on the tape of
/// the prefix verifier of the same child.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn record(
    p: &BinPcsParams,
    op: &SlabOpening,
    layout: &Layout,
    slot: usize,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<Recorded, String> {
    let names = SLOTS.get(slot).ok_or("no such child slot")?;
    let id = |name: &str| layout.id(name).ok_or_else(|| format!("missing {name} segment"));
    let segs = transcript::Segs {
        keccak: id("tree")?,
        tape: id(names.tape)?,
        data: id(names.data)?,
    };
    let exposed = std::mem::take(&mut spec.dynamic_positions);
    let open = transcript::record(layout, segs, rec, dst, op, words, spec, p)?;
    let pins = std::mem::replace(&mut spec.dynamic_positions, exposed);
    Ok(Recorded { open, pins })
}

/// Close the one tape of the key after every slot's stream and the
/// key's own tail are recorded.
pub(in crate::transition::join) fn seal(
    p: &BinPcsParams,
    layout: &Layout,
    rec: TranscriptRecorder,
    dst: &[SqueezeDstSpan],
    opened: &[Recorded],
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<(), String> {
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    let streams: Vec<_> = opened.iter().map(|r| &r.open).collect();
    transcript::seal(layout, tree, rec, dst, &streams, words, spec, p)?;
    Ok(())
}

/// The sumcheck, the reads of the final codeword and the authenticated
/// paths of the opening in child slot `slot`, after [`seal`]. `root`,
/// `main`, `point` and `value` locate the commitment root and the unified
/// terminal claim the prefix verifier of the same child left.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn wire(
    p: &BinPcsParams,
    claim: &Claim,
    op: &SlabOpening,
    scope: Scope,
    layout: &Layout,
    slot: usize,
    opened: &Recorded,
    (root, off): (dsig_slab::SegId, usize),
    (main, point, value): (dsig_slab::SegId, usize, usize),
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<Read, String> {
    let names = SLOTS.get(slot).ok_or("no such child slot")?;
    let d = p.final_vars + p.log_inv_rate;
    let id = |name: &str| layout.id(name).unwrap();
    let t = &opened.open.0;
    let exposed = std::mem::replace(&mut spec.dynamic_positions, opened.pins.clone());
    sumcheck::compile_into(
        layout,
        id(names.mle),
        t,
        &claim.0,
        claim.1,
        words,
        spec,
    )?;

    // Use a 10-variable transform over the same domain. The coefficient
    // of degree 512 is live. Slots 513..1023 must be zero, including
    // their padding. The short MLE tree begins after slot 1023.
    let mut pad = StructWordRegion::new(t.seg, 13, 3);
    for w in 0..8 {
        pad.push_xor(513, 511, L::same(w));
    }
    spec.word_regions.push(pad);
    let d0 = p.word_vars + p.log_inv_rate;
    let mut coeffs = op.pcs.final_coeffs.clone();
    coeffs.resize(1024, E::ZERO);
    let layers = eval_additive_fft_layers(&coeffs, d0, p.total_folds(), 10, d - 10);
    let code = layers.into_iter().next().ok_or("empty final codeword")?;

    if t.seg != id(names.data) {
        return Err("final coefficients outside the data segment".into());
    }
    if let Some(shared) = layout.id(COEFFS) {
        // Block `slot` of the shared segment is this opening's
        // coefficients, so one transform covers every slot.
        spec.link_ranges.push(LinkRangeRule {
            src_seg: t.seg,
            src_word_base: t.final_word,
            src_stride_log: 3,
            dst_seg: shared,
            dst_word_base: slot * 1024 * 8,
            dst_stride_log: 3,
            count: 1024,
            word_pairs: (0..5).map(|j| (j, j)).collect(),
        });
        let from = layout.word_range(t.seg).start + t.final_word;
        let to = layout.word_range(shared).start + slot * 1024 * 8;
        words.copy_within(from..from + 1024 * 8, to);
    }
    let reads = id("reads");
    let block = 128 * slot;
    let shift = p.total_folds() - p.fold_schedule[0];
    let mask = (1u64 << d) - 1;
    let mut queries = Vec::with_capacity(t.raw_queries.len());
    for &raw in &t.raw_queries {
        let pos = ((raw >> shift) & mask) as usize;
        queries.push(((slot << d) | pos, limbs(&code[pos])));
    }
    // The address is the position in this slot's block of the arena.
    let mut address = L::same(5);
    if slot != 0 {
        address = address.with_const((slot as u64) << d);
    }
    let mut addr = StructWordRegion::new(reads, layout.segment(reads).vars - 9, 3);
    addr.push_and(
        block,
        p.queries,
        L::from_const(mask),
        L::zero().with_term(T::same(6, ShiftOp::Srl(shift as u8))),
        address,
    );
    spec.word_regions.push(addr);
    spec.link_ranges.push(LinkRangeRule {
        src_seg: t.seg,
        src_word_base: t.query_word,
        src_stride_log: 0,
        dst_seg: reads,
        dst_word_base: 8 * block + 6,
        dst_stride_log: 3,
        count: p.queries,
        word_pairs: vec![(0, 0)],
    });
    super::authenticated::wire(
        layout,
        words,
        spec,
        p,
        op,
        t,
        scope == Scope::Register,
        slot,
    )?;
    if spec.dynamic_positions.len() != 31 + 5 * (p.bit_vars + 1) || spec.transcript.is_none() {
        return Err("expected authenticated opening ports".into());
    }
    // The combined tape binds the state. Supply the root and
    // the unified terminal evaluation by internal copies.
    for (src_seg, src_word_base, src_stride_log, dst_word_base, dst_stride_log, count, width) in [
        (root, off, 0, t.root_word, 0, 1, 6),
        (main, point, 6, sumcheck::POINT_WORD, 3, p.bit_vars, 5),
        (main, value, 0, sumcheck::VALUE_WORD, 0, 1, 5),
    ] {
        spec.link_ranges.push(LinkRangeRule {
            src_seg,
            src_word_base,
            src_stride_log,
            dst_seg: t.seg,
            dst_word_base,
            dst_stride_log,
            count,
            word_pairs: (0..width).map(|j| (j, j)).collect(),
        });
    }
    spec.dynamic_positions = exposed;
    Ok(Read {
        code,
        queries,
        raw: t.raw_queries.clone(),
    })
}

/// The key of a layout whose openings are wired: the one transform from
/// the final coefficients to the arena and the one lookup that reads it,
/// with `read[i]` the codeword and reads of child slot `i`. A slot the
/// key does not use holds the zero codeword and is read by no draw.
pub(in crate::transition::join) fn finish(
    p: &BinPcsParams,
    layout: Layout,
    mut words: Vec<u64>,
    mut spec: crate::unified::UnifiedStepSpec,
    read: &[Read],
) -> Result<Assembly, String> {
    let (fft, lookup) = codeword(&layout, p)?;
    let d = p.final_vars + p.log_inv_rate;
    let slots = 1usize << fft.batch_vars;
    if read.len() > slots {
        return Err("more openings than codeword blocks".into());
    }
    if let Some(shared) = layout.id(COEFFS) {
        // The canonical zero tail of every coefficient slot.
        let mut tails = StructWordRegion::new(shared, layout.segment(shared).vars - 9, 3);
        for w in 5..8 {
            tails.push_xor(0, slots << 10, L::same(w));
        }
        spec.word_regions.push(tails);
    }
    spec.fft_gkr = Some(fft);
    let mut arena = vec![0u64; (5 * slots) << d];
    for (r, block) in read.iter().zip(arena.chunks_exact_mut(5 << d)) {
        for (tuple, v) in block.chunks_exact_mut(5).zip(&r.code) {
            tuple.copy_from_slice(&limbs(v));
        }
    }
    lookup.fill_tuple_arena(&layout, &arena, &mut words);
    let first: [u64; 5] = arena[..5].try_into().unwrap();
    let mut queries = vec![(0, first); 128 * slots];
    for (i, r) in read.iter().enumerate() {
        queries[128 * i..128 * i + r.queries.len()].copy_from_slice(&r.queries);
    }
    lookup.fill_tuple_queries(&layout, &queries, &mut words);
    // The lookup assigns its whole reads segment. Word six of a row is
    // not its own: it holds the draw the row's address is cut from.
    let base = layout.word_range(lookup.query_seg).start;
    for (i, r) in read.iter().enumerate() {
        for (q, &raw) in r.raw.iter().enumerate() {
            words[base + 8 * (128 * i + q) + 6] = raw;
        }
    }
    // A key without an opening is completed by its caller, who validates.
    if !read.is_empty() {
        spec.validate(&layout).map_err(why)?;
    }
    Ok(Assembly {
        key: key(layout, spec, lookup)?,
        words,
    })
}

/// The transform from the final coefficients to the codeword, and the
/// lookup reading it. The FFT and lookup share exactly one copy of each
/// codeword. Columns 0..5 carry the value, 5 the Base2 address and 6 the
/// draw. Without the shared coefficient segment there is one codeword,
/// transformed from the slots of `data`. With it there are two, one per
/// child slot, under one block coordinate.
fn codeword(layout: &Layout, p: &BinPcsParams) -> Result<(Radix4FftGkrSpec, SelfShoutCo), String> {
    let d = p.final_vars + p.log_inv_rate;
    let shared = layout.id(COEFFS);
    let batch = usize::from(shared.is_some());
    let fft = Radix4FftGkrSpec {
        d0: p.word_vars + p.log_inv_rate,
        total_folds: p.total_folds(),
        final_vars: 10,
        log_inv_rate: d - 10,
        cw_seg: layout.id("tuples").ok_or("missing codeword segment")?,
        order: crate::fft_gkr::CodewordOrder::Tuple,
        coeffs_seg: match shared {
            Some(seg) => seg,
            None => layout.id("data").ok_or("missing data segment")?,
        },
        coeffs_sub: 0,
        batch_vars: batch,
    };
    let lookup = SelfShoutCo::new_tuple(
        layout,
        "tuples",
        "reads",
        d + batch,
        7 + batch,
        6,
        5,
        ShoutDigitBase::Base2,
    )
    .map_err(why)?;
    Ok((fft, lookup))
}

// Keep the ThreeStage rate and work budget. The smaller verifier table
// removes rounds at the same tail size. One KeccakCo covers every row of
// the tree segment.
fn key(layout: Layout, spec: crate::unified::UnifiedStepSpec, lookup: SelfShoutCo) -> Result<Key, String> {
    let pcs = super::compact_params(layout.committed_vars())?;
    let keccak = layout.id("tree").ok_or("missing Keccak segment")?;
    let instances = layout.word_range(keccak).len() / 64;
    Ok(Key {
        protocol: Protocol::Projected,
        pcs,
        layout,
        spec,
        keccak: vec![KeccakCo {
            seg: keccak,
            instances,
            variant: Variant::TurboShake12,
        }],
        lookup,
    })
}

/// A key with the coprocessors and codeword relation of every compact key
/// but no opening to verify: its codewords and final coefficients are
/// zero and every read is of entry zero. The caller supplies every other
/// equation, including a transcript over the `tree` rows.
pub(in crate::transition::join) fn childless(
    layout: Layout,
    words: Vec<u64>,
    spec: crate::unified::UnifiedStepSpec,
) -> Result<Assembly, String> {
    let p = super::compact_params(layout.committed_vars())?;
    finish(&p, layout, words, spec, &[])
}

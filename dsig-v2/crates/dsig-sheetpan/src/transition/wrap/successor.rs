//! Assemble the in-circuit verifier of Slab openings: transcript tape,
//! sumcheck, authenticated Merkle paths and fold arithmetic. A key
//! verifies one opening per child slot, in four phases: `record` each
//! opening's stream on the one tape, `seal` the tape after the key's own
//! tail, `wire` each opening's sumcheck, reads and paths, and `finish`
//! with the one transform and lookup over every slot's final codeword.
//!
//! A key whose children's tables are opened together
//! (`dsig_binfield::pcs::forest`) verifies one opening of all of them:
//! [`anchor`] each child's slot where its prefix verifier ends,
//! [`record_pool`] the one stream, `seal`, then [`wire_pool`]: every
//! slot's claim, weight and stage-0 paths, and in the first slot the
//! rounds, the later trees and the one final codeword.
use super::{
    authenticated::{self, Slot, Source},
    fold_arith,
    opening::Key,
    pathdata, sumcheck, transcript,
};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::fft_gkr::{Radix4FftGkrSpec, eval_additive_fft_layers};
use crate::structured::{LinkRangeRule, StructWordLin as L, StructWordRegion, StructWordTerm as T};
use dsig_binfield::{BinExt as E, BinPcsParams, pcs::forest::ForestProof};
use dsig_slab::{
    Claim, KeccakCo, Layout, SlabOpening, keccak::Variant,
    pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo, TargetPart},
    word_ops::ShiftOp,
};

pub(in crate::transition) struct Assembly {
    pub(in crate::transition) key: Key,
    pub(in crate::transition) words: Vec<u64>,
}

fn why(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

pub(in crate::transition) fn dummy(params: &BinPcsParams) -> SlabOpening {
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
pub(in crate::transition) enum Scope {
    Register,
    Authenticate,
}

/// The segments of one child slot's verifier: the opening's, then the
/// prefix verifier's and the fold's. The first slot keeps the bare names.
/// The Keccak segment `tree`, the codeword arena `tuples` and its `reads`
/// are shared by every slot. The first two slots hold a whole opening
/// each. A further slot holds what one table of an opening of several
/// needs (the first tree's paths and fibers, the table's claim and
/// weight), in narrower segments, and has no `twiddles`.
pub(in crate::transition) struct Names {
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

macro_rules! names {
    ($slot:literal) => {
        Names {
            tape: concat!("tape", $slot),
            data: concat!("data", $slot),
            mle: concat!("mle", $slot),
            route: concat!("route", $slot),
            branches: concat!("branches", $slot),
            affine: concat!("affine", $slot),
            twiddles: concat!("twiddles", $slot),
            kg: concat!("kg", $slot),
            ss: concat!("ss", $slot),
            main: concat!("main", $slot),
            claims: concat!("claims", $slot),
            header: concat!("header", $slot),
            pin: concat!("pin", $slot),
            line: concat!("line", $slot),
        }
    };
}

pub(in crate::transition) const SLOTS: [Names; 4] =
    [names!(""), names!("1"), names!("2"), names!("3")];

/// The pointer segment of the codeword lookup: one pointer word per read.
pub(in crate::transition) const PTRS: &str = "ptrs";

/// The word of a reads row that enables its port, pinned to one. Words
/// 0..5 hold the value, 5 the address and 6 the draw it is cut from.
const EN_WORD: usize = 7;

/// The final coefficients of every slot, one 1,024-slot block each, in a
/// layout whose keys verify two children. The transform to the shared
/// arena reads them here.
pub(in crate::transition) const COEFFS: &str = "coeffs";

/// The segments of one opening verifier beside a Keccak segment of
/// `tree` variables: 25 for 8,192 instances, 26 for 16,384.
pub(in crate::transition) fn segments(d: usize, tree: usize) -> Vec<(&'static str, usize)> {
    let mut segments = vec![
        ("tree", tree),
        ("tape", 20),
        ("data", 22),
        ("mle", 22),
        ("tuples", d + 9),
        ("reads", 16),
        (PTRS, 13),
    ];
    segments.extend(super::authenticated::SEGMENTS);
    segments
}

/// One opening after its stream is recorded: the transcript ports, the
/// calls before the stream, and the opening's own pins.
pub(in crate::transition) struct Recorded {
    open: (transcript::Ports, usize),
    pins: Vec<usize>,
}

/// The final codeword of one verified opening, its reads of it and the
/// draws that address them.
pub(in crate::transition) struct Read {
    code: Vec<E>,
    queries: Vec<(usize, [u64; 5])>,
    raw: Vec<u64>,
}

impl Recorded {
    /// The slot's data segment and the number of calls before its
    /// opening's stream, for [`seal`].
    pub(in crate::transition) fn anchor(&self) -> (dsig_slab::SegId, usize) {
        (self.open.0.seg, self.open.1)
    }

    /// The segment, word and value of the 25-word state the prefix
    /// verifier of this slot's child ended in. The opening circuit holds
    /// it linked to the Keccak rows.
    pub(in crate::transition) fn prefix_state(&self) -> (dsig_slab::SegId, usize, &[u64]) {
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
pub(in crate::transition) fn record(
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

/// The children of a key that verifies one opening of all their tables:
/// the one stream, in the first child's data segment, and every child's
/// slot where its prefix verifier ended.
pub(in crate::transition) struct Pool {
    lead: transcript::Ports,
    anchors: Vec<transcript::Anchor>,
}

impl Pool {
    /// Each slot's data segment and the number of calls before its prefix
    /// verifier's last state, for [`seal`].
    pub(in crate::transition) fn anchors(&self) -> Vec<(dsig_slab::SegId, usize)> {
        self.anchors.iter().map(|a| (a.seg, a.prior)).collect()
    }
}

/// Stand at the end of the prefix verifier of the child in slot `slot`,
/// whose table, committed at `root`, is opened together with the other
/// children's. Its state and root are internal: [`seal`] and
/// [`wire_pool`] link them.
pub(in crate::transition) fn anchor(
    p: &BinPcsParams,
    root: &[u8; 48],
    layout: &Layout,
    slot: usize,
    rec: &mut TranscriptRecorder,
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<transcript::Anchor, String> {
    let names = SLOTS.get(slot).ok_or("no such child slot")?;
    let id = |name: &str| layout.id(name).ok_or_else(|| format!("missing {name} segment"));
    let segs = transcript::Segs {
        keccak: id("tree")?,
        tape: id(names.tape)?,
        data: id(names.data)?,
    };
    let exposed = std::mem::take(&mut spec.dynamic_positions);
    let anchor = transcript::anchor(layout, segs, rec, root, words, spec, p);
    spec.dynamic_positions = exposed;
    anchor
}

/// Record the stream of the one opening `proof` of every anchored child's
/// table, as a duplex of its own under `context`, on the tape that holds
/// the children's prefix verifiers.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition) fn record_pool(
    p: &BinPcsParams,
    proof: &ForestProof,
    context: &[u8],
    layout: &Layout,
    anchors: Vec<transcript::Anchor>,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<Pool, String> {
    let (lead, _) =
        transcript::record_pool(layout, &anchors, context, rec, dst, proof, words, spec, p)?;
    Ok(Pool { lead, anchors })
}

/// A proof of the shape of one opening of `tables` tables under `params`,
/// for a registration compile.
pub(in crate::transition) fn dummy_pool(params: &BinPcsParams, tables: usize) -> ForestProof {
    let mut rest = dummy(params).pcs;
    rest.lane_evals.clear();
    ForestProof {
        lane_evals: vec![vec![[E::ZERO; 64]]; tables],
        index_rounds: vec![[E::ZERO; 2]; tables.max(1).ilog2() as usize],
        stage0: vec![],
        rest,
    }
}

/// Close the one tape of the key after every slot's stream and the
/// key's own tail are recorded. `anchors` names each slot's data segment
/// and the calls before the state its opening starts from
/// ([`Recorded::anchor`], [`Pool::anchors`]).
pub(in crate::transition) fn seal(
    p: &BinPcsParams,
    layout: &Layout,
    rec: TranscriptRecorder,
    dst: &[SqueezeDstSpan],
    anchors: &[(dsig_slab::SegId, usize)],
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<(), String> {
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    transcript::seal(layout, tree, rec, dst, anchors, words, spec, p)?;
    Ok(())
}

// The final codeword of the opening whose stream is `t` and whose final
// coefficients are `coeffs`: the zero slots after the coefficients, block
// `slot` of the shared coefficient segment, and the reads of the codeword
// at the draws, in block `slot` of the arena.
fn final_reads(
    p: &BinPcsParams,
    coeffs: &[E],
    layout: &Layout,
    slot: usize,
    t: &transcript::Ports,
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<Read, String> {
    let names = SLOTS.get(slot).ok_or("no such child slot")?;
    let d = p.final_vars + p.log_inv_rate;
    let id = |name: &str| layout.id(name).unwrap();
    // Use a 10-variable transform over the same domain. The coefficient
    // of degree 512 is live. Slots 513..1023 must be zero, including
    // their padding. The short MLE tree begins after slot 1023.
    let mut pad = StructWordRegion::new(t.seg, 13, 3);
    for w in 0..8 {
        pad.push_xor(513, 511, L::same(w));
    }
    spec.word_regions.push(pad);
    let d0 = p.word_vars + p.log_inv_rate;
    let mut coeffs = coeffs.to_vec();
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
    Ok(Read {
        code,
        queries,
        raw: t.raw_queries.clone(),
    })
}

// The root of a table and the terminal claim of its child's unified
// argument, copied into the table's data segment `data`, whose origin is
// `origin` (`transcript::origin`): the root from word `off` of `root`, the
// point and value from `main`.
fn boundary(
    p: &BinPcsParams,
    (data, origin): (dsig_slab::SegId, usize),
    root_word: usize,
    (root, off): (dsig_slab::SegId, usize),
    (main, point, value): (dsig_slab::SegId, usize, usize),
    spec: &mut crate::unified::UnifiedStepSpec,
) {
    for (src_seg, src_word_base, src_stride_log, dst_word_base, dst_stride_log, count, width) in [
        (root, off, 0, root_word - origin, 0, 1, 6),
        (main, point, 6, sumcheck::POINT_WORD - origin, 3, p.bit_vars, 5),
        (main, value, 0, sumcheck::VALUE_WORD - origin, 0, 1, 5),
    ] {
        spec.link_ranges.push(LinkRangeRule {
            src_seg,
            src_word_base,
            src_stride_log,
            dst_seg: data,
            dst_word_base,
            dst_stride_log,
            count,
            word_pairs: (0..width).map(|j| (j, j)).collect(),
        });
    }
}

/// The sumcheck, the reads of the final codeword and the authenticated
/// paths of the opening in child slot `slot`, after [`seal`]. `root`,
/// `main`, `point` and `value` locate the commitment root and the unified
/// terminal claim the prefix verifier of the same child left.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition) fn wire(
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
    let read = final_reads(p, &op.pcs.final_coeffs, layout, slot, t, words, spec)?;
    let source = match scope {
        Scope::Register => Source::Blank,
        Scope::Authenticate => Source::Own(&op.pcs),
    };
    let whole = Slot {
        index: slot,
        trees: 3,
        // Every slot before this one holds a whole opening.
        offset: slot * authenticated::PathLayout::rows(p, 3)?,
        root: (t.seg, t.root_word),
        twiddles: id(names.twiddles),
        combined: None,
        pinned: true,
    };
    authenticated::wire(layout, words, spec, p, source, t, &whole)?;
    if spec.dynamic_positions.len() != 31 + 5 * (p.bit_vars + 1) || spec.transcript.is_none() {
        return Err("expected authenticated opening ports".into());
    }
    // The combined tape binds the state. Supply the root and
    // the unified terminal evaluation by internal copies.
    boundary(p, (t.seg, 0), t.root_word, (root, off), (main, point, value), spec);
    spec.dynamic_positions = exposed;
    Ok(read)
}

/// The verifier of the one opening `proof` of every pooled child's table,
/// after [`seal`]. `claims[i]`, `roots[i]` and `mains[i]` are the terminal
/// claim, the root's location and the unified segment with the claim's
/// point and value words that the prefix verifier of child `i` left.
///
/// Every slot: its table's claim and weight (`sumcheck::compile_pool`) and
/// the paths and fold of its stage-0 fiber at the one set of draws. The
/// first slot: the rounds, the later trees of the combined word, the
/// combination of the tables' stage-0 folds by the index weights
/// (`fold_arith::combine`), to which the stage-1 fiber is bound, and the
/// one final codeword, in block 0 of the arena.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition) fn wire_pool(
    p: &BinPcsParams,
    claims: &[Claim],
    proof: &ForestProof,
    scope: Scope,
    layout: &Layout,
    pool: &Pool,
    roots: &[(dsig_slab::SegId, usize)],
    mains: &[(dsig_slab::SegId, usize, usize)],
    words: &mut [u64],
    spec: &mut crate::unified::UnifiedStepSpec,
) -> Result<Read, String> {
    let t = &pool.lead;
    let n = pool.anchors.len();
    if claims.len() != n || roots.len() != n || mains.len() != n || n > SLOTS.len() {
        return Err("pooled children".into());
    }
    if spec.transcript.is_none() {
        return Err("expected a sealed tape".into());
    }
    let id = |name: &str| layout.id(name).ok_or_else(|| format!("missing {name} segment"));
    // The pins an opening of one table would have are links here.
    let exposed = std::mem::take(&mut spec.dynamic_positions);
    let mut tables = Vec::with_capacity(n);
    for (i, (anchor, claim)) in pool.anchors.iter().zip(claims).enumerate() {
        tables.push(sumcheck::Table {
            tape: anchor.tape,
            data: anchor.seg,
            weight: id(SLOTS[i].mle)?,
            point: &claim.0,
            value: claim.1,
        });
    }
    let weights = sumcheck::compile_pool(layout, t, &tables, words, spec)?;
    let read = final_reads(p, &proof.rest.final_coeffs, layout, 0, t, words, spec)?;
    // The fibers of the combined word, at the index weights the head's
    // rows hold.
    let fibers = match scope {
        Scope::Register => None,
        Scope::Authenticate => {
            let at = layout.word_range(t.seg).start + 8 * weights;
            let e: Vec<E> = (0..n)
                .map(|i| crate::structured::RowBinExtRegion::read_slot(&words[at..], 0, i, 0))
                .collect();
            if proof.stage0.len() != n || proof.rest.openings.len() != p.fold_schedule.len() {
                return Err("pooled opening shape".into());
            }
            Some(pathdata::combined(p, proof, &e, &t.raw_queries, &t.folds)?)
        }
    };
    let twiddles = id(SLOTS[0].twiddles)?;
    let mut affine = Vec::with_capacity(n);
    // The first slot's rows are a whole opening's; each further slot's
    // are one tree's and follow them.
    let (whole, single) = (
        authenticated::PathLayout::rows(p, 3)?,
        authenticated::PathLayout::rows(p, 1)?,
    );
    for (i, anchor) in pool.anchors.iter().enumerate() {
        let lead = i == 0;
        let source = match &fibers {
            None => Source::Blank,
            Some(later) => Source::Shared(
                &proof.stage0[i],
                lead.then(|| (later, &proof.rest.openings[1..])),
            ),
        };
        let slot = Slot {
            index: i,
            trees: if lead { 3 } else { 1 },
            offset: if lead { 0 } else { whole + (i - 1) * single },
            root: (anchor.seg, t.root_word - anchor.origin),
            twiddles,
            combined: lead.then(|| fold_arith::combined(n)),
            pinned: false,
        };
        authenticated::wire(layout, words, spec, p, source, t, &slot)?;
        affine.push(id(SLOTS[i].affine)?);
    }
    fold_arith::combine(layout, words, spec, &affine, (t.seg, weights), p.queries)?;
    for ((anchor, &root), &main) in pool.anchors.iter().zip(roots).zip(mains) {
        boundary(p, (anchor.seg, anchor.origin), t.root_word, root, main, spec);
    }
    spec.dynamic_positions = exposed;
    Ok(read)
}

/// The key of a layout whose openings are wired: the one transform from
/// the final coefficients to the arena and the one lookup that reads it,
/// with `read[i]` the codeword and reads of child slot `i`. A slot the
/// key does not use holds the zero codeword and is read by no draw.
pub(in crate::transition) fn finish(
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
    let tuples = layout.word_range(fft.cw_seg).start;
    for (i, r) in read.iter().enumerate() {
        for (j, v) in r.code.iter().enumerate() {
            let at = tuples + 8 * ((i << d) | j);
            words[at..at + 5].copy_from_slice(&limbs(v));
        }
    }
    // Every row is a port: the reads of each opening, then rows of entry
    // zero, each enabled.
    let reads = layout.id("reads").ok_or("missing reads segment")?;
    let base = layout.word_range(reads).start;
    let first: [u64; 5] = words[tuples..tuples + 5].try_into().unwrap();
    for row in 0..128 * slots {
        let at = base + 8 * row;
        words[at..at + 5].copy_from_slice(&first);
        words[at + 5] = 0;
        words[at + 6] = 0;
        words[at + EN_WORD] = 1;
    }
    for (i, r) in read.iter().enumerate() {
        for (q, (&(addr, vals), &raw)) in r.queries.iter().zip(&r.raw).enumerate() {
            let at = base + 8 * (128 * i + q);
            words[at..at + 5].copy_from_slice(&vals);
            words[at + 5] = addr as u64;
            words[at + 6] = raw;
        }
    }
    let mut enable = StructWordRegion::new(reads, layout.segment(reads).vars - 9, 3);
    enable.push_xor(0, 128 * slots, L::same(EN_WORD as u32).with_const(1));
    spec.word_regions.push(enable);
    lookup.fill_pointers(&layout, &mut words);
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
/// codeword: entry `j` of `tuples` is eight words, the value in 0..5. A
/// read is a port of its `reads` row: value 0..5, address 5, enable 7.
/// Without the shared coefficient segment there is one codeword,
/// transformed from the slots of `data`. With it there are two, one per
/// child slot, under one block coordinate.
fn codeword(layout: &Layout, p: &BinPcsParams) -> Result<(Radix4FftGkrSpec, PointerLinkCo), String> {
    let d = p.final_vars + p.log_inv_rate;
    let shared = layout.id(COEFFS);
    let batch = usize::from(shared.is_some());
    let tuples = layout.id("tuples").ok_or("missing codeword segment")?;
    let fft = Radix4FftGkrSpec {
        d0: p.word_vars + p.log_inv_rate,
        total_folds: p.total_folds(),
        final_vars: 10,
        log_inv_rate: d - 10,
        cw_seg: tuples,
        order: crate::fft_gkr::CodewordOrder::Tuple,
        coeffs_seg: match shared {
            Some(seg) => seg,
            None => layout.id("data").ok_or("missing data segment")?,
        },
        coeffs_sub: 0,
        batch_vars: batch,
    };
    let target = LinkTarget {
        parts: vec![TargetPart { seg: tuples, entry_vars: d + batch, slot_vars: 9, columns: (0..5).map(|c| 64 * c).collect() }],
        indexed: true,
    };
    let host = LinkHost {
        seg: layout.id("reads").ok_or("missing reads segment")?,
        lane_vars: 7 + batch,
        stride_vars: 9,
        ptr_seg: layout.id(PTRS).ok_or("missing pointer segment")?,
        ports: vec![LinkPort { en_word: EN_WORD, addr_word: Some(5), val_words: (0..5).collect() }],
    };
    let lookup = PointerLinkCo::new(layout, target, vec![host]).map_err(why)?.bound();
    Ok((fft, lookup))
}

// Keep the ThreeStage rate and work budget. The smaller verifier table
// removes rounds at the same tail size. One KeccakCo covers every row of
// the tree segment.
fn key(layout: Layout, spec: crate::unified::UnifiedStepSpec, lookup: PointerLinkCo) -> Result<Key, String> {
    let pcs = super::compact_params(layout.committed_vars())?;
    let keccak = layout.id("tree").ok_or("missing Keccak segment")?;
    let instances = layout.word_range(keccak).len() / 64;
    Ok(Key {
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
pub(in crate::transition) fn childless(
    layout: Layout,
    words: Vec<u64>,
    spec: crate::unified::UnifiedStepSpec,
) -> Result<Assembly, String> {
    let p = super::compact_params(layout.committed_vars())?;
    finish(&p, layout, words, spec, &[])
}

//! Assemble the in-circuit verifier of a Slab opening: transcript tape,
//! sumcheck, authenticated Merkle paths and fold arithmetic. The projected
//! verifier and the recursive cycle build their keys through `assemble_in`.
use super::{
    opening::{Key, Protocol},
    sumcheck, transcript,
};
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

/// The unified segment of a second child slot. A layout that has it
/// reserves Keccak rows for two openings.
pub(in crate::transition::join) const SECOND: &str = "main1";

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

pub(in crate::transition::join) struct Incoming {
    pub tape: transcript::Origin,
    pub root: (dsig_slab::SegId, usize),
    pub main: dsig_slab::SegId,
    pub point: usize,
    pub value: usize,
}

#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn assemble_in(
    p: &BinPcsParams,
    claim: &Claim,
    op: &SlabOpening,
    scope: Scope,
    layout: Layout,
    mut words: Vec<u64>,
    mut spec: crate::unified::UnifiedStepSpec,
    incoming: Incoming,
    tail: Option<&mut transcript::Trailer<'_>>,
) -> Result<Assembly, String> {
    let d = p.final_vars + p.log_inv_rate;
    let id = |name: &str| layout.id(name).unwrap();
    let segs = transcript::Segs {
        keccak: id("tree"),
        tape: id("tape"),
        data: id("data"),
    };
    let exposed = std::mem::take(&mut spec.dynamic_positions);
    let Incoming {
        tape: origin,
        root: (root, off),
        main,
        point,
        value,
    } = incoming;
    let (t, _) =
        transcript::compile_with_tail(&layout, segs, origin, op, &mut words, &mut spec, p, tail)?;
    sumcheck::compile_into(
        &layout,
        id("mle"),
        &t,
        &claim.0,
        claim.1,
        &mut words,
        &mut spec,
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
    let code = &layers[0];

    if t.seg != segs.data {
        return Err("final coefficients outside the data segment".into());
    }
    let (fft, lookup) = codeword(&layout, p)?;
    spec.fft_gkr = Some(fft);
    let reads = id("reads");
    let limbs = |v: &E| v.0.map(|x| x.0);
    lookup.fill_tuple_arena(
        &layout,
        &code.iter().flat_map(limbs).collect::<Vec<_>>(),
        &mut words,
    );
    let shift = p.total_folds() - p.fold_schedule[0];
    let mask = (1u64 << d) - 1;
    let mut queries = vec![(0, limbs(&code[0])); 128];
    let mut draws = vec![];
    for (q, &raw) in t.raw_queries.iter().enumerate() {
        let pos = ((raw >> shift) & mask) as usize;
        queries[q] = (pos, limbs(&code[pos]));
        draws.push((raw, code[pos]));
    }
    lookup.fill_tuple_queries(&layout, &queries, &mut words);
    let mut addr = StructWordRegion::new(reads, 7, 3);
    addr.push_and(
        0,
        p.queries,
        L::from_const(mask),
        L::zero().with_term(T::same(6, ShiftOp::Srl(shift as u8))),
        L::same(5),
    );
    spec.word_regions.push(addr);
    spec.link_ranges.push(LinkRangeRule {
        src_seg: t.seg,
        src_word_base: t.query_word,
        src_stride_log: 0,
        dst_seg: reads,
        dst_word_base: 6,
        dst_stride_log: 3,
        count: p.queries,
        word_pairs: vec![(0, 0)],
    });
    let base = layout.word_range(reads).start;
    for (q, &raw) in t.raw_queries.iter().enumerate() {
        words[base + 8 * q + 6] = raw;
    }
    super::authenticated::wire(
        &layout,
        &mut words,
        &mut spec,
        p,
        op,
        &t,
        scope == Scope::Register,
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
    spec.validate(&layout).map_err(why)?;
    Ok(Assembly {
        key: key(layout, spec, lookup)?,
        words,
    })
}

/// The transform from the final coefficients (slots of `data`) to the
/// codeword, and the lookup reading it. The FFT and lookup share exactly
/// one copy of the codeword. Columns 0..5 carry the value, 5 the Base2
/// address and 6 the draw.
fn codeword(layout: &Layout, p: &BinPcsParams) -> Result<(Radix4FftGkrSpec, SelfShoutCo), String> {
    let d = p.final_vars + p.log_inv_rate;
    let fft = Radix4FftGkrSpec {
        d0: p.word_vars + p.log_inv_rate,
        total_folds: p.total_folds(),
        final_vars: 10,
        log_inv_rate: d - 10,
        cw_seg: layout.id("tuples").ok_or("missing codeword segment")?,
        order: crate::fft_gkr::CodewordOrder::Tuple,
        coeffs_seg: layout.id("data").ok_or("missing data segment")?,
        coeffs_sub: 0,
        batch_vars: 0,
    };
    let lookup =
        SelfShoutCo::new_tuple(layout, "tuples", "reads", d, 7, 6, 5, ShoutDigitBase::Base2)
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
/// but no opening to verify: its codeword and final coefficients are zero
/// and all 128 reads are of entry zero. The caller supplies every other
/// equation, including a transcript over the `tree` rows.
pub(in crate::transition::join) fn childless(
    layout: Layout,
    mut words: Vec<u64>,
    mut spec: crate::unified::UnifiedStepSpec,
) -> Result<Assembly, String> {
    let p = super::compact_params(layout.committed_vars())?;
    let (fft, lookup) = codeword(&layout, &p)?;
    spec.fft_gkr = Some(fft);
    let d = p.final_vars + p.log_inv_rate;
    lookup.fill_tuple_arena(&layout, &vec![0; 5 << d], &mut words);
    lookup.fill_tuple_queries(&layout, &[(0, [0u64; 5]); 128], &mut words);
    Ok(Assembly {
        key: key(layout, spec, lookup)?,
        words,
    })
}

//! Assemble the in-circuit verifier of a Slab opening: transcript tape,
//! sumcheck, authenticated Merkle paths and fold arithmetic. The projected
//! verifier and the recursive cycle build their keys through `assemble_in`.
use super::{
    opening::{Key, Protocol},
    sumcheck, transcript,
};
use crate::fft_gkr::{Radix4FftGkrSpec, eval_additive_fft_layers};
use crate::structured::{LinkRangeRule, StructWordLin as L, StructWordRegion, StructWordTerm as T};
use dsig_binfield::{BinExt as E, BinPcsParams, BinTarget};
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
    Algebra,
    Register,
    Authenticate,
}

pub(in crate::transition::join) fn segments(d: usize, auth: bool) -> Vec<(&'static str, usize)> {
    let mut segments = vec![
        if auth { ("tree", 25) } else { ("keccak", 20) },
        ("tape", 21),
        ("data", 22),
        ("mle", 22),
        ("tuples", d + 9),
        ("reads", 16),
    ];
    if auth {
        segments.extend(super::authenticated::SEGMENTS);
    }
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
    state: [u64; 25],
    claim: &Claim,
    op: &SlabOpening,
    scope: Scope,
    layout: Layout,
    mut words: Vec<u64>,
    mut spec: crate::unified::UnifiedStepSpec,
    incoming: Option<Incoming>,
    tail: Option<&mut transcript::Trailer<'_>>,
) -> Result<Assembly, String> {
    let auth = scope != Scope::Algebra;
    let d = p.final_vars + p.log_inv_rate;
    let id = |name: &str| layout.id(name).unwrap();
    let segs = transcript::Segs {
        keccak: id(if auth { "tree" } else { "keccak" }),
        tape: id("tape"),
        data: id("data"),
    };
    let exposed = std::mem::take(&mut spec.dynamic_positions);
    let (origin, links) = match incoming {
        Some(input) => (
            input.tape,
            Some((input.root, input.main, input.point, input.value)),
        ),
        None => (transcript::Origin::Standalone(state), None),
    };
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

    spec.fft_gkr = Some(Radix4FftGkrSpec {
        d0,
        total_folds: p.total_folds(),
        final_vars: 10,
        log_inv_rate: d - 10,
        cw_seg: id("tuples"),
        order: crate::fft_gkr::CodewordOrder::Tuple,
        coeffs_seg: t.seg,
        coeffs_sub: 0,
    });
    // The FFT and lookup share exactly one copy of the codeword.
    // Columns 0..5 carry the value, 5 the Base2 address and 6 the draw.
    let reads = id("reads");
    let lookup = SelfShoutCo::new_tuple(
        &layout,
        "tuples",
        "reads",
        d,
        7,
        6,
        5,
        ShoutDigitBase::Base2,
    )
    .map_err(why)?;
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
    if auth {
        super::authenticated::wire(
            &layout,
            &mut words,
            &mut spec,
            p,
            op,
            &t,
            scope == Scope::Register,
        )?;
    } else {
        let data = layout.word_range(t.seg).start;
        for i in 0..t.folds.len() {
            for off in [data + t.alpha_word + 64 * i, data + t.beta_word + 8 * i] {
                spec.dynamic_positions.extend(off..off + 5);
            }
        }
        for q in 0..p.queries {
            let off = layout.word_range(reads).start + 8 * q;

            spec.dynamic_positions.push(off + 6);
            spec.dynamic_positions.extend(off..off + 5);
        }
    }
    if let Some(((root, off), main, point, value)) = links {
        if !auth
            || spec.dynamic_positions.len() != 31 + 5 * (p.bit_vars + 1)
            || spec.transcript.is_none()
        {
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
    } else if !exposed.is_empty() {
        return Err("unexpected prefix pins".into());
    }
    spec.validate(&layout).map_err(why)?;
    let key = Key {
        protocol: if links.is_some() {
            Protocol::Projected
        } else if auth {
            Protocol::Authenticated
        } else {
            Protocol::Successor
        },
        pcs: if links.is_some() {
            // Keep the ThreeStage rate and work budget. The smaller
            // verifier table removes two rounds at the same tail size.
            if layout.committed_vars() != 27 {
                return Err("unexpected projected width".into());
            }
            super::compact_params()?
        } else {
            BinPcsParams::for_target(layout.committed_vars(), BinTarget::Classical128)
                .map_err(why)?
        },
        layout,
        spec,
        keccak: vec![KeccakCo {
            seg: segs.keccak,
            instances: if auth { 8192 } else { 256 },
            variant: Variant::TurboShake12,
        }],
        lookup,
    };
    Ok(Assembly {
        key,
        words,
    })
}

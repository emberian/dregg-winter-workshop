//! Three-stage coset coordinates for the leftmost pair at each fold.
//! The three stages share the same sampled index. At a stage boundary
//! the previous y is the point of the selected extension symbol; subtract
//! the next fiber's address-bit contributions to obtain its origin.
use crate::gadgets::subspace_g0_invs;
use crate::structured::{
    LinkRangeRule, RowBinExtLin as L, RowBinExtRegion, RowBinExtTerm as T, StructWordLin as W,
    StructWordRegion, StructWordTerm as U,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, GF2_64, pcs::Subspaces};
use dsig_slab::{Layout, word_ops::ShiftOp};

use super::authenticated::PathLayout;
use super::fold_arith::FINAL_BITS;

fn term(i: usize) -> T {
    T::same_gf64((i / 8) as u32, (i % 8) as u8)
}

fn shifted(i: usize, op: ShiftOp) -> W {
    W::zero().with_term(U::same(i as u32, op))
}

pub(super) fn build_for(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    shape: PathLayout,
) -> Result<(), String> {
    let route = layout.id("route").ok_or("missing query route")?;
    let seg = layout.id("twiddles").ok_or("missing fold coordinates")?;
    if words.len() != layout.words() || [route, seg].iter().any(|&s| layout.segment(s).vars != 18) {
        return Err("unexpected ThreeStage coordinate layout".into());
    }
    let depths = shape.depths;
    let steps: usize = depths.iter().sum();
    let domain = FINAL_BITS + steps;
    // Each lane holds one x per fold, a final y per stage, one shifted
    // word and one basis contribution per nontrivial address bit, then
    // the raw transcript draw. At most 30 words in the longer schedule.
    let shifts = steps + depths.len();
    let temporary = steps - depths[0] - (depths.len() - 1);
    let deltas = shifts + temporary;
    let raw_column = deltas + temporary;
    debug_assert!(raw_column < 32);
    let inv = subspace_g0_invs(domain, steps + 1);
    let subs = Subspaces::coset(domain, steps + 1);
    let mut bit = StructWordRegion::new(seg, 7, 5);
    let mut field = RowBinExtRegion::new(seg, 7, 2);
    field.packed_gf64_slots = 0b1111;
    spec.link_ranges.push(LinkRangeRule {
        src_seg: route,
        src_word_base: 0,
        src_stride_log: 5,
        dst_seg: seg,
        dst_word_base: raw_column,
        dst_stride_log: 5,
        count: shape.draws,
        word_pairs: vec![(0, 0)],
    });

    // The first draw indexes an aligned 2^first_fold-symbol base fiber.
    // The 26-bit outer proof folds five symbols at stage zero; the
    // 27/29-bit controls fold six.
    let offset = subs.twiddle(0, 0).0;
    let base_bits = depths[0] as u8;
    let mask = (1u64 << domain) - (1u64 << base_bits);
    bit.push_and(
        0,
        shape.draws,
        shifted(raw_column, ShiftOp::Sll(base_bits)),
        W::from_const(mask),
        W::same(0).with_const(offset),
    );
    let source = layout.word_range(route).start;
    let dst = layout.word_range(seg).start;
    for q in 0..shape.draws {
        let raw = words[source + 32 * q];
        let row = &mut words[dst + 32 * q..][..32];
        row[raw_column] = raw;
        row[0] = offset ^ ((raw << base_bits) & mask);
    }
    let lanes = &mut words[layout.word_range(seg)];
    let mut start = 0;
    for (stage, depth) in depths.into_iter().enumerate() {
        let end = start + depth;
        // The normalized subspace recurrence moves from the leftmost
        // coordinate of a pair to that pair's image after folding.
        for i in start..end {
            let x = term(i);
            let out = if i + 1 == end { steps + stage } else { i + 1 };
            let scale = inv[i + 1];
            field.push_mul(
                0,
                shape.draws,
                L::zero().with_term(x).with_term(T { frob: 1, ..x }),
                L::constant(BinExt::from_gf64(scale)),
                L::zero().with_term(term(out)),
            );
            for row in lanes.chunks_exact_mut(32).take(shape.draws) {
                let x = GF2_64(row[i]);
                row[out] = ((x.square() ^ x) * scale).0;
            }
        }
        if end == steps {
            break;
        }

        // At step s the low basis vector is 1, so bit zero needs only
        // an AND. Each other bit selects a full basis word using its
        // sign mask. step_basis contains no affine offset.
        let first = (end - depths[0]) as u8;
        let y = steps + stage;
        let mut diff = W::same(y as u32).with_term(U::same(end as u32, ShiftOp::Id));
        let begin = first as usize - stage;
        let count = depths[stage + 1] - 1;
        for b in 0..count {
            let pos = begin + b;
            let shift = ShiftOp::Sll(63 - first - b as u8 - 1);
            let basis = subs.step_basis(end)[b].0;
            let temp = shifts + pos;
            let delta = deltas + pos;
            bit.push_xor(
                0,
                shape.draws,
                shifted(raw_column, shift).with_term(U::same(temp as u32, ShiftOp::Id)),
            );
            bit.push_and(
                0,
                shape.draws,
                shifted(temp, ShiftOp::Sar(63)),
                W::from_const(basis),
                W::same(delta as u32),
            );
            diff = diff.with_term(U::same(delta as u32, ShiftOp::Id));
            for row in lanes.chunks_exact_mut(32).take(shape.draws) {
                row[temp] = shift.apply(row[raw_column]);
                row[delta] = ShiftOp::Sar(63).apply(row[temp]) & basis;
            }
        }
        bit.push_and(
            0,
            shape.draws,
            shifted(raw_column, ShiftOp::Srl(first)),
            W::from_const(1),
            diff,
        );
        for row in lanes.chunks_exact_mut(32).take(shape.draws) {
            let d = deltas + begin;
            let selected = row[d..d + count].iter().fold(0, |acc, &w| acc ^ w);
            row[end] = row[y] ^ ((row[raw_column] >> first) & 1) ^ selected;
        }
        start = end;
    }
    spec.word_regions.push(bit);
    spec.binext_regions.push(field);
    Ok(())
}

#[test]
fn three_stage_coordinates_match_native_coset() {
    check_coordinates(false, 27, 14, 29, [(0, 6), (6, 10), (10, 14)]);
}

#[test]
fn projected_coordinates_match_native_coset() {
    check_coordinates(true, 25, 12, 23, [(0, 6), (6, 9), (9, 12)]);
}

#[test]
fn forest_outer_coordinates_match_native_coset() {
    let params =
        dsig_binfield::BinPcsParams::for_target(26, dsig_binfield::BinTarget::Classical128)
            .unwrap();
    let shape = PathLayout::for_params(&params).unwrap();
    check_coordinates_shape(shape, 24, 11, 22, [(0, 5), (5, 8), (8, 11)]);
}

#[cfg(test)]
fn check_coordinates(
    compact: bool,
    domain: usize,
    steps: usize,
    raw_column: usize,
    spans: [(usize, usize); 3],
) {
    check_coordinates_shape(PathLayout::new(compact), domain, steps, raw_column, spans)
}

#[cfg(test)]
fn check_coordinates_shape(
    shape: PathLayout,
    domain: usize,
    steps: usize,
    raw_column: usize,
    spans: [(usize, usize); 3],
) {
    let layout = Layout::new(&[("route", 18), ("twiddles", 18)]).unwrap();
    let input = layout.word_range(layout.id("route").unwrap()).start;
    let output = layout.word_range(layout.id("twiddles").unwrap()).start;
    let mut words = vec![0; layout.words()];
    let mut spec = super::opening::empty();
    let subs = Subspaces::coset(domain, steps + 1);
    for q in 0..shape.draws {
        words[input + 32 * q] = match q {
            0 => 0,
            1 | 2 => u64::MAX,
            3..=23 => 1 << (q - 3),
            _ => (q as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
        }
    }
    build_for(&layout, &mut words, &mut spec, shape).unwrap();
    assert_eq!(spec.binext_regions[0].rows.len(), steps);
    assert_eq!(
        spec.word_regions[0].rows.len(),
        if shape.compact { 11 } else { 15 }
    );
    spec.validate(&layout).unwrap();
    let check = |table: &[u64]| {
        spec.check_witness(
            &dsig_slab::Bits {
                layout: &layout,
                words: table,
            },
            &[],
        )
    };
    check(&words).unwrap();
    for q in 0..shape.draws {
        let first = (words[input + 32 * q] & ((1 << (domain - shape.depths[0])) - 1)) as usize;
        let row = &words[output + 32 * q..][..32];
        for (stage, (start, end)) in spans.into_iter().enumerate() {
            let index = first >> (end - shape.depths[0]);
            for i in start..end {
                assert_eq!(row[i], subs.twiddle(i, index << (end - i - 1)).0);
            }
            assert_eq!(row[steps + stage], subs.point(end, index).0);
        }
    }
    let last = output + (shape.draws - 1) * 32;
    for i in (last..=last + raw_column).chain([input, input + 32 * (shape.draws - 1)]) {
        words[i] ^= 1;
        assert!(check(&words).is_err(), "unconstrained word {i}");
        words[i] ^= 1;
    }
}

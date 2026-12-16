//! ThreeStage coset coordinates for the leftmost pair at each fold.
//! The three stages share the same sampled index. At a stage boundary
//! the previous y is the point of the selected extension symbol; subtract
//! its low four address contributions to obtain the next fiber's origin.
use crate::gadgets::subspace_g0_invs;
use crate::structured::{
    LinkRangeRule, RowBinExtLin as L, RowBinExtRegion, RowBinExtTerm as T, StructWordLin as W,
    StructWordRegion, StructWordTerm as U,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, GF2_64, pcs::Subspaces};
use dsig_slab::{Layout, word_ops::ShiftOp};

use super::DRAWS;
const DOMAIN: usize = 27;
const STEPS: usize = 14;
// One lane of 32 packed base words per draw. Words 0..14 are x,
// 14..17 are the y coordinates of the last pairs. Two triples of
// temporary shifted words and two triples of masked basis deltas follow.
const SHIFT: usize = 17;
const DELTA: usize = 23;
const RAW: usize = 29;

fn term(i: usize) -> T {
    T::same_gf64((i / 8) as u32, (i % 8) as u8)
}

fn shifted(i: usize, op: ShiftOp) -> W {
    W::zero().with_term(U::same(i as u32, op))
}

pub(super) fn build(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let route = layout.id("route").ok_or("missing query route")?;
    let seg = layout.id("twiddles").ok_or("missing fold coordinates")?;
    if words.len() != layout.words() || [route, seg].iter().any(|&s| layout.segment(s).vars != 18) {
        return Err("unexpected ThreeStage coordinate layout".into());
    }
    let inv = subspace_g0_invs(DOMAIN, STEPS + 1);
    let subs = Subspaces::coset(DOMAIN, STEPS + 1);
    let mut bit = StructWordRegion::new(seg, 7, 5);
    let mut field = RowBinExtRegion::new(seg, 7, 2);
    field.packed_gf64_slots = 0b1111;
    spec.link_ranges.push(LinkRangeRule {
        src_seg: route,
        src_word_base: 0,
        src_stride_log: 5,
        dst_seg: seg,
        dst_word_base: RAW,
        dst_stride_log: 5,
        count: DRAWS,
        word_pairs: vec![(0, 0)],
    });

    // The base fiber covers 64 positions in the coset X^27 + U_27.
    let offset = subs.twiddle(0, 0).0;
    let mask = (1u64 << DOMAIN) - 64;
    bit.push_and(
        0,
        DRAWS,
        shifted(RAW, ShiftOp::Sll(6)),
        W::from_const(mask),
        W::same(0).with_const(offset),
    );
    let source = layout.word_range(route).start;
    let dst = layout.word_range(seg).start;
    for q in 0..DRAWS {
        let raw = words[source + 32 * q];
        let row = &mut words[dst + 32 * q..][..32];
        row[RAW] = raw;
        row[0] = offset ^ ((raw << 6) & mask);
    }
    let lanes = &mut words[layout.word_range(seg)];
    for (stage, (start, end)) in [(0, 6), (6, 10), (10, 14)].into_iter().enumerate() {
        // The normalized subspace recurrence moves from the leftmost
        // coordinate of a pair to that pair's image after folding.
        for i in start..end {
            let x = term(i);
            let out = if i + 1 == end { STEPS + stage } else { i + 1 };
            let scale = inv[i + 1];
            field.push_mul(
                0,
                DRAWS,
                L::zero().with_term(x).with_term(T { frob: 1, ..x }),
                L::constant(BinExt::from_gf64(scale)),
                L::zero().with_term(term(out)),
            );
            for row in lanes.chunks_exact_mut(32).take(DRAWS) {
                let x = GF2_64(row[i]);
                row[out] = ((x.square() ^ x) * scale).0;
            }
        }
        if end == STEPS {
            break;
        }

        // At step s the low basis vector is 1, so bit zero needs only
        // an AND. Each other bit selects a full basis word using its
        // sign mask. step_basis contains no affine offset.
        let first = (4 * stage) as u8;
        let y = STEPS + stage;
        let mut diff = W::same(y as u32).with_term(U::same(end as u32, ShiftOp::Id));
        for b in 0..3 {
            let pos = 3 * stage + b;
            let shift = ShiftOp::Sll(63 - first - b as u8 - 1);
            let basis = subs.step_basis(end)[b].0;
            let temp = SHIFT + pos;
            let delta = DELTA + pos;
            bit.push_xor(
                0,
                DRAWS,
                shifted(RAW, shift).with_term(U::same(temp as u32, ShiftOp::Id)),
            );
            bit.push_and(
                0,
                DRAWS,
                shifted(temp, ShiftOp::Sar(63)),
                W::from_const(basis),
                W::same(delta as u32),
            );
            diff = diff.with_term(U::same(delta as u32, ShiftOp::Id));
            for row in lanes.chunks_exact_mut(32).take(DRAWS) {
                row[temp] = shift.apply(row[RAW]);
                row[delta] = ShiftOp::Sar(63).apply(row[temp]) & basis;
            }
        }
        bit.push_and(
            0,
            DRAWS,
            shifted(RAW, ShiftOp::Srl(first)),
            W::from_const(1),
            diff,
        );
        for row in lanes.chunks_exact_mut(32).take(DRAWS) {
            let d = DELTA + 3 * stage;
            row[end] = row[y] ^ ((row[RAW] >> first) & 1) ^ row[d] ^ row[d + 1] ^ row[d + 2];
        }
    }
    spec.word_regions.push(bit);
    spec.binext_regions.push(field);
    Ok(())
}

#[test]
fn three_stage_coordinates_match_native_coset() {
    let layout = Layout::new(&[("route", 18), ("twiddles", 18)]).unwrap();
    let input = layout.word_range(layout.id("route").unwrap()).start;
    let output = layout.word_range(layout.id("twiddles").unwrap()).start;
    let mut words = vec![0; layout.words()];
    let mut spec = super::opening::empty();
    let subs = Subspaces::coset(DOMAIN, STEPS + 1);
    for q in 0..DRAWS {
        words[input + 32 * q] = match q {
            0 => 0,
            1 | 2 => u64::MAX,
            3..=23 => 1 << (q - 3),
            _ => (q as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
        }
    }
    build(&layout, &mut words, &mut spec).unwrap();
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
    for q in 0..DRAWS {
        let first = (words[input + 32 * q] & ((1 << 21) - 1)) as usize;
        let row = &words[output + 32 * q..][..32];
        for (stage, (start, end)) in [(0, 6), (6, 10), (10, 14)].into_iter().enumerate() {
            let index = first >> (4 * stage);
            for i in start..end {
                assert_eq!(row[i], subs.twiddle(i, index << (end - i - 1)).0);
            }
            assert_eq!(row[STEPS + stage], subs.point(end, index).0);
        }
    }
    let last = output + (DRAWS - 1) * 32;
    for i in (last..=last + RAW).chain([input, input + 32 * (DRAWS - 1)]) {
        words[i] ^= 1;
        assert!(check(&words).is_err(), "unconstrained word {i}");
        words[i] ^= 1;
    }
}

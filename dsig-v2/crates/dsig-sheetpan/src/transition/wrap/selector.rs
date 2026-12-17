//! Bind each fold to its symbol in the next authenticated extension fiber.
//! Draws keep their original order, even when two of them visit the same leaf.
//! The fold circuit owns the input links, output equations and canonical tails.
//! In one opening of several tables the stage-0 word is a combination of the
//! tables' words, so the symbol of the stage-1 fiber is bound to the slot
//! that holds the combination of their folds instead of this slot's own fold.

use super::fold_arith::{EXT, OUT};
use crate::structured::{
    CrossSegMask, RowBinExtLin as E, RowBinExtRegion, RowBinExtTerm, StructWordLin as W,
    StructWordRegion,
};
use crate::unified::UnifiedStepSpec;
use dsig_slab::{Layout, word_ops::ShiftOp};

#[cfg(test)]
use super::DRAWS;
use super::authenticated::PathLayout;
use super::fold_arith::SLOT_VARS;
const WORD_VARS: usize = SLOT_VARS + 3;
// Each selector uses one slot for the address bits and one per
// internal node, except the root which is the previous fold output.
const SCRATCH: usize = 192;

pub(super) fn build_for(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    shape: PathLayout,
    combined: Option<usize>,
) -> Result<(), String> {
    let affine = layout.id(shape.names.affine).ok_or("missing affine segment")?;
    let route = layout.id(shape.names.route).ok_or("missing route segment")?;
    if layout.segment(affine).vars != 24
        || layout.segment(route).vars != 18
        || words.len() != layout.words()
    {
        return Err("ThreeStage selector layout".into());
    }
    let route_start = layout.word_range(route).start;
    let mut bits = StructWordRegion::new(affine, 7, WORD_VARS);
    let mut mux = RowBinExtRegion::new(affine, 7, SLOT_VARS);
    mux.tail_lane_end = 0; // checked by fold_arith on the same slots
    let depths = shape.depths;
    for stage in 0..2 {
        let depth = depths[stage + 1];
        let addr = 1 + stage;
        let scratch = SCRATCH + ((1 << depths[1]) - 1) * stage;
        let mut src = EXT[stage];
        let mut dst = scratch + 1;
        for b in 0..depth {
            // Constrain the complete GF64 word, so no separate boolean
            // equation or extension-field padding is needed for the bit.
            let control = 8 * scratch + b;
            bits.push_cross_and(
                0,
                shape.draws,
                W::from_const(1),
                CrossSegMask {
                    seg: route,
                    lane_vars: 7,
                    word_vars: 5,
                    word_idx: addr as u32,
                    lane_base: 0,
                    op: ShiftOp::Srl(b as u8),
                },
                0,
                W::same(control as u32),
            );
            let bit = E::zero().with_term(RowBinExtTerm::same_gf64(scratch as u32, b as u8));
            let pairs = 1usize << (depth - b - 1);
            for i in 0..pairs {
                let left = (src + 2 * i) as u32;
                let result = match (pairs, stage, combined) {
                    (1, 0, Some(slot)) => slot,
                    (1, ..) => OUT[stage],
                    _ => dst + i,
                };
                // bit * (left + right) = left + result in characteristic two.
                mux.push_mul(
                    0,
                    shape.draws,
                    bit.clone(),
                    E::same(left).with_same(left + 1),
                    E::same(left).with_same(result as u32),
                );
            }
            for q in 0..shape.draws {
                let value = (words[route_start + 32 * q + addr] >> b) & 1;
                let lane = layout.word_range(affine).start + (q << WORD_VARS);
                words[lane + control] = value;
                if pairs == 1 {
                    // Leave the independently computed fold output intact.
                    continue;
                }
                for i in 0..pairs {
                    let from = lane + (src + 2 * i + value as usize) * 8;
                    words.copy_within(from..from + 5, lane + (dst + i) * 8);
                }
            }
            src = dst;
            dst += pairs;
        }
    }
    spec.word_regions.push(bits);
    spec.binext_regions.push(mux);
    Ok(())
}

#[test]
fn three_stage_selectors_bind_each_draw() {
    check_selectors(false, 4);
}

#[test]
fn projected_selectors_bind_each_draw() {
    check_selectors(true, 3);
}

#[cfg(test)]
fn check_selectors(compact: bool, depth: usize) {
    let width = 1usize << depth;
    let mask = width - 1;
    use dsig_slab::Bits;
    let layout = Layout::new(&[("affine", 24), ("route", 18)]).unwrap();
    let mut words = vec![0; layout.words()];
    let route = layout.word_range(layout.id("route").unwrap()).start;
    let affine = layout.word_range(layout.id("affine").unwrap()).start;
    let mut spec = super::opening::empty();
    // All offsets occur in each stage. Include repeats and nonzero high
    // address bits. Every limb carries distinct stage, offset and lane data.
    for q in 0..DRAWS {
        let lane = affine + (q << WORD_VARS);
        let addr = 0x15500 + q % width + ((q * 13 + 5) % width) * width;
        for stage in 0..2 {
            let pos = addr >> (depth * stage);
            words[route + 32 * q + 1 + stage] = pos as u64;
            for i in 0..width {
                for j in 0..5 {
                    words[lane + (EXT[stage] + i) * 8 + j] =
                        (1 + j + (i << 4) + (q << 8) + (stage << 16)) as u64;
                }
            }
            let from = lane + (EXT[stage] + (pos & mask)) * 8;
            words.copy_within(from..from + 5, lane + 8 * OUT[stage]);
        }
    }
    build_for(&layout, &mut words, &mut spec, PathLayout::new(compact), None).unwrap();
    assert_eq!(spec.word_regions.last().unwrap().rows.len(), 2 * depth);
    assert_eq!(spec.binext_regions.last().unwrap().rows.len(), 2 * mask);
    spec.validate(&layout).unwrap();
    let check = |words: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words,
            },
            &[],
        )
    };
    check(&words).unwrap();
    for stage in 0..2 {
        let q = DRAWS - 1;
        let lane = affine + (q << WORD_VARS);
        let index = route + 32 * q + 1 + stage;
        let offset = words[index] as usize & mask;
        for (i, mask) in [
            (index, 1 << (depth - 1)),
            (lane + (SCRATCH + stage * mask) * 8, 2),
            (lane + (SCRATCH + stage * mask + mask - 1) * 8, 1),
            (lane + (EXT[stage] + offset) * 8 + 4, 1),
            (lane + OUT[stage] * 8 + 2, 1),
        ] {
            words[i] ^= mask;
            assert!(check(&words).is_err(), "unbound selector word {i}");
            words[i] ^= mask;
        }
    }
}

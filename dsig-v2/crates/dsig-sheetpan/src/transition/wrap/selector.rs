//! Bind each fold to its symbol in the next authenticated extension fiber,
//! by the rows of `Dsig.Sheetpan.Fibers.select`
//! (`Dsig.Sheetpan.FibersSound.select_symbol`).
//! Draws keep their original order, even when two of them visit the same leaf.
//! The fold rows own the input links, output equations and canonical tails.
//! In one opening of several tables the stage-0 word is a combination of the
//! tables' words, so the symbol of the stage-1 fiber is bound to the slot
//! that holds the combination of their folds instead of this slot's own fold.

use super::fold_arith::OUT;
use super::pieces::{Rows, schedule};
use crate::unified::UnifiedStepSpec;
use dsig_slab::Layout;

use super::authenticated::PathLayout;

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
    let ps = [shape.draws, combined.unwrap_or(OUT[0]), schedule(&shape)?];
    Rows::Select.install(&ps, layout, &[route, affine], words, spec)
}

#[test]
fn selectors_bind_each_draw() {
    check_selectors(27, [3, 3]);
    check_selectors(28, [4, 3]);
}

#[cfg(test)]
fn check_selectors(bit_vars: usize, depths: [usize; 2]) {
    use super::DRAWS;
    use super::fold_arith::{EXT, SLOT_VARS};
    use dsig_slab::Bits;
    const WORD_VARS: usize = SLOT_VARS + 3;
    // The slot of the first stage's address bits; its layers follow.
    const SCRATCH: usize = 192;
    let widths = depths.map(|d| 1usize << d);
    let layout = Layout::new(&[("affine", 24), ("route", 18)]).unwrap();
    let mut words = vec![0; layout.words()];
    let route = layout.word_range(layout.id("route").unwrap()).start;
    let affine = layout.word_range(layout.id("affine").unwrap()).start;
    let mut spec = super::opening::empty();
    // All offsets occur in each stage. Include repeats and nonzero high
    // address bits. Every limb carries distinct stage, offset and lane data.
    for q in 0..DRAWS {
        let lane = affine + (q << WORD_VARS);
        let addr = 0x15500 + q % widths[0] + ((q * 13 + 5) % widths[1]) * widths[0];
        for stage in 0..2 {
            let width = widths[stage];
            let pos = addr >> (depths[0] * stage);
            words[route + 32 * q + 1 + stage] = pos as u64;
            for i in 0..width {
                for j in 0..5 {
                    words[lane + (EXT[stage] + i) * 8 + j] =
                        (1 + j + (i << 4) + (q << 8) + (stage << 16)) as u64;
                }
            }
            let from = lane + (EXT[stage] + (pos & (width - 1))) * 8;
            words.copy_within(from..from + 5, lane + 8 * OUT[stage]);
        }
    }
    build_for(&layout, &mut words, &mut spec, PathLayout::registered(bit_vars), None).unwrap();
    assert_eq!(spec.word_regions.last().unwrap().rows.len(), depths[0] + depths[1]);
    assert_eq!(spec.binext_regions.last().unwrap().rows.len(), widths[0] + widths[1] - 2);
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
        let last = widths[stage] - 1;
        let offset = words[index] as usize & last;
        let scratch = SCRATCH + stage * (widths[0] - 1);
        for (i, mask) in [
            (index, 1 << (depths[stage] - 1)),
            (lane + scratch * 8, 2),
            (lane + (scratch + last - 1) * 8, 1),
            (lane + (EXT[stage] + offset) * 8 + 4, 1),
            (lane + OUT[stage] * 8 + 2, 1),
        ] {
            words[i] ^= mask;
            assert!(check(&words).is_err(), "unbound selector word {i}");
            words[i] ^= mask;
        }
    }
}

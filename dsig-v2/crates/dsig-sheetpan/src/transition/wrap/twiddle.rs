//! Three-stage coset coordinates for the leftmost pair at each fold, by the
//! rows of `Dsig.Sheetpan.Fibers.points`, whose meaning is
//! `Dsig.Sheetpan.FibersSound.points_twiddle` and `points_point`. The three
//! stages share one sampled index.
use crate::unified::UnifiedStepSpec;
use dsig_binfield::pcs::Subspaces;
use dsig_slab::Layout;

use super::authenticated::PathLayout;
use super::fold_arith::FINAL_BITS;
use super::pieces::{Rows, schedule};

/// Bind the coordinates of every draw's folds to its raw word on the route:
/// word `i` of a lane is the twiddle of step `i` at the first pair of its
/// layer, and word `steps + st` the point that stage `st` folds to.
pub(super) fn build_for(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    shape: PathLayout,
) -> Result<(), String> {
    let route = layout.id(shape.names.route).ok_or("missing query route")?;
    let seg = layout.id(shape.names.twiddles).ok_or("missing fold coordinates")?;
    if words.len() != layout.words() || [route, seg].iter().any(|&s| layout.segment(s).vars != 18) {
        return Err("unexpected ThreeStage coordinate layout".into());
    }
    Rows::Points.install(&[shape.draws, schedule(&shape)?], layout, &[route, seg], words, spec)?;
    let depths = shape.depths;
    let steps: usize = depths.iter().sum();
    let subs = Subspaces::coset(FINAL_BITS + steps, steps + 1);
    let (source, dst) = (layout.word_range(route).start, layout.word_range(seg).start);
    for q in 0..shape.draws {
        let mut index = words[source + 32 * q] as usize & ((1 << shape.heights[0]) - 1);
        let row = &mut words[dst + 32 * q..][..32];
        let mut end = 0;
        for (stage, depth) in depths.into_iter().enumerate() {
            let start = end;
            end += depth;
            if stage != 0 {
                index >>= depth;
            }
            for i in start..end {
                row[i] = subs.twiddle(i, index << (end - i - 1)).0;
            }
            row[steps + stage] = subs.point(end, index).0;
        }
    }
    Ok(())
}

#[test]
fn coordinates_match_native_coset() {
    check_coordinates(27, 25, 12, 23, [(0, 6), (6, 9), (9, 12)]);
    check_coordinates(28, 26, 13, 26, [(0, 6), (6, 10), (10, 13)]);
}

#[cfg(test)]
fn check_coordinates(
    bit_vars: usize,
    domain: usize,
    steps: usize,
    raw_column: usize,
    spans: [(usize, usize); 3],
) {
    let shape = PathLayout::registered(bit_vars);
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
    assert_eq!(spec.word_regions[0].rows.len(), if steps == 12 { 11 } else { 13 });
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

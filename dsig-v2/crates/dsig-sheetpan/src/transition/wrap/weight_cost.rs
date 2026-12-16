//! Cost of the verifier's static range reads on a registered SFR2 key.
//! The independent dense and factored evaluations must agree. Timings
//! include initialization and exclude all other parts of verification.
use crate::unified::{FixedQuery, UnifiedStepSpec, slot_list};
use dsig_binfield::{BinExt, BinTranscript, poly::eq_table};
use dsig_slab::Layout;
use std::time::Instant;

/// Time both paths on one deterministically chosen non-Boolean point.
/// No proof or witness enters the calculation.
pub fn report(layout: &Layout, spec: &UnifiedStepSpec) -> String {
    let (r, l, p) = spec.link_dims();
    let mut tx = BinTranscript::new(b"SFR2/static-link-measurement");
    let point = tx.challenge_exts(layout.bit_vars() - 6);
    let pair = eq_table(&tx.challenge_exts(p));
    let rules = eq_table(&tx.challenge_exts(r));
    let ranges: Vec<_> = spec
        .link_ranges
        .iter()
        .enumerate()
        .filter(|(_, rule)| rule.count == 1)
        .map(|(i, rule)| {
            (
                rules[i],
                layout.word_range(rule.src_seg).start + rule.src_word_base,
                layout.word_range(rule.dst_seg).start + rule.dst_word_base,
                rule.word_pairs.as_slice(),
            )
        })
        .collect();
    let words: usize = ranges.iter().map(|(_, _, _, pairs)| pairs.len()).sum();
    let slots: usize = ranges
        .iter()
        .filter(|(_, a, b, pairs)| slot_list(*a, *b, pairs))
        .map(|(_, _, _, pairs)| pairs.len() / 5)
        .sum();
    let timed = |packed: bool| {
        let now = Instant::now();
        let mut q = FixedQuery::new(&point, &pair);
        let mut weight = BinExt::ZERO;
        for &(er, src, dst, pairs) in &ranges {
            weight ^= er
                * if packed {
                    q.sum(src, dst, pairs)
                } else {
                    q.literal(src, dst, pairs)
                };
        }
        (weight, now.elapsed())
    };
    let (before, literal) = timed(false);
    let (after, factored) = timed(true);
    assert_eq!(before, after, "static link weight mismatch");
    format!(
        "SFR2 vars={} pins={} regions={}/{} outer={} link_dims=[{r},{l},{p}] singleton_ranges={} pairs={words} factored_slots={slots} residual_pairs={} literal={literal:?} factored={factored:?}",
        layout.bit_vars(),
        spec.dynamic_positions.len(),
        spec.word_regions.len(),
        spec.binext_regions.len(),
        spec.max_outer_vars(),
        ranges.len(),
        words - 5 * slots,
    )
}

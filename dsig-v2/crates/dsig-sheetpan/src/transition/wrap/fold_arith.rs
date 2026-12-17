//! Affine folding of the three independently authenticated fibers of
//! each [6,4,4] or [6,3,3] draw. The selector consumes the first two outputs. The
//! enclosing circuit binds the last to the queried final codeword and
//! supplies the transcript challenges at ALPHA and BETA.

use crate::structured::{
    LinkRangeRule, RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, pcs::Subspaces};
use dsig_slab::Layout;

#[cfg(test)]
use super::DRAWS;
use super::authenticated::PathLayout;

// Both fixed profiles end at a 13-bit codeword. Stage outputs, the two
// input fibers and the challenge ports keep the same addresses.
pub(super) const FINAL_BITS: usize = 13;
pub(super) const SLOT_VARS: usize = 8;
pub(super) const STRIDE: usize = SLOT_VARS + 3;
const SHARED: usize = 127;

// The first eleven slots are packed base words (eight slots of input,
// three slots of coordinates). All other slots have canonical tails.
const COORD: usize = 8 * 8;
pub(super) const EXT: [usize; 2] = [16, 32];
pub(super) const OUT: [usize; 3] = [110, 125, 140];
const PRODUCT: usize = 141;
const DELTA: usize = 48;

pub(super) const ALPHA: usize = (SHARED << STRIDE) + 16 * 8;
pub(super) const BETA: usize = (SHARED << STRIDE) + 32 * 8;

// One opening of several tables, in the first table's segment: the index
// weights on the shared lane, and on each draw's lane the other tables'
// stage-0 folds and the running combination. No fold or selector uses
// these slots.
const WEIGHT: usize = 96;
const OTHER: usize = 161;
const ACC: usize = 168;
const TABLES: usize = 8;

/// The slot of each draw's lane that holds the combination of `n` tables'
/// stage-0 folds ([`combine`]).
pub(super) const fn combined(n: usize) -> usize {
    ACC + n - 1
}

/// Combine the stage-0 folds of the tables of one opening by the index
/// weights: `fibers[i]` is table `i`'s fiber segment, whose slot `OUT[0]`
/// holds its fold of each draw, and the weights `e_i` are the `fibers.len()`
/// cells from `weights.1` of the segment `weights.0`. The first table's
/// segment receives the others' folds and the weights by links and holds
/// `sum_i e_i fold_i` in slot [`combined`] of each draw's lane: the rows
/// are `Dsig.Sheetpan.Forest.fibers`
/// (`Dsig.Sheetpan.ForestSound.fibers_sound`). The fold is linear in the
/// fiber, so this is the fold of the combined word's fiber.
pub(super) fn combine(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    fibers: &[dsig_slab::SegId],
    weights: (dsig_slab::SegId, usize),
    draws: usize,
) -> Result<(), String> {
    let n = fibers.len();
    if !(2..=TABLES).contains(&n) || fibers.iter().any(|&f| layout.segment(f).vars != 24) {
        return Err("ThreeStage fiber combination shape".into());
    }
    let lead = fibers[0];
    let base = layout.word_range(lead).start;
    let pairs: Vec<_> = (0..5).map(|j| (j, j)).collect();
    for (i, &seg) in fibers.iter().enumerate().skip(1) {
        let to = (OTHER + i - 1) * 8;
        spec.link_ranges.push(LinkRangeRule {
            src_seg: seg,
            src_word_base: OUT[0] * 8,
            src_stride_log: STRIDE,
            dst_seg: lead,
            dst_word_base: to,
            dst_stride_log: STRIDE,
            count: draws,
            word_pairs: pairs.clone(),
        });
        let from = layout.word_range(seg).start + OUT[0] * 8;
        for q in 0..draws {
            let a = from + (q << STRIDE);
            words.copy_within(a..a + 5, base + (q << STRIDE) + to);
        }
    }
    let to = (SHARED << STRIDE) + WEIGHT * 8;
    spec.link_ranges.push(LinkRangeRule {
        src_seg: weights.0,
        src_word_base: weights.1 * 8,
        src_stride_log: 3,
        dst_seg: lead,
        dst_word_base: to,
        dst_stride_log: 3,
        count: n,
        word_pairs: pairs,
    });
    let from = layout.word_range(weights.0).start + weights.1 * 8;
    for i in 0..n {
        words.copy_within(from + 8 * i..from + 8 * i + 5, base + to + 8 * i);
    }
    let params = [draws, n, SHARED, WEIGHT, OUT[0], OTHER, ACC].map(|x| x as u64);
    crate::lean_piece::Template::decode(crate::lean_piece::FOREST_FIBERS)?
        .piece(&params)?
        .install(layout, &[lead], words, spec)
}

/// Map a leaf's serialized payload word directly to its algebraic
/// input. Base symbols are packed, extension symbols use five of eight
/// words. The two consumers share these slots for every draw.
pub(super) fn payload(stage: usize, word: usize) -> usize {
    if stage == 0 {
        word
    } else {
        (EXT[stage - 1] + word / 5) * 8 + word % 5
    }
}

fn packed(word: usize) -> T {
    T::same_gf64((word / 8) as u32, (word % 8) as u8)
}

fn shared(slot: usize) -> T {
    T::fixed(slot as u32, 0, SHARED as u32)
}

fn term(t: T) -> L {
    L::zero().with_term(t)
}

/// The folds of the stages `shape` authenticates. `twiddles` holds the
/// coordinates of every draw (`twiddle::build_for`): they are a function
/// of the draw alone, so the slots of one opening read one copy.
pub(super) fn build_for(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    folds: &[(BinExt, BinExt)],
    twiddles: dsig_slab::SegId,
    shape: PathLayout,
) -> Result<(), String> {
    let segment = |name: &str, vars| {
        layout
            .id(name)
            .filter(|&id| layout.segment(id).vars == vars)
            .ok_or_else(|| format!("expected {vars}-bit {name}"))
    };
    let affine = segment(shape.names.affine, 24)?;
    if layout.segments().get(twiddles.0).is_none_or(|s| s.vars != 18) {
        return Err("expected 18-bit fold coordinates".into());
    }
    let depths = shape.depths;
    let steps: usize = depths.iter().sum();
    let coordinates = steps + depths.len();
    if words.len() != layout.words() || folds.len() != steps {
        return Err("ThreeStage affine fold shape".into());
    }

    spec.link_ranges.push(LinkRangeRule {
        src_seg: twiddles,
        src_word_base: 0,
        src_stride_log: 5,
        dst_seg: affine,
        dst_word_base: COORD,
        dst_stride_log: STRIDE,
        count: shape.draws,
        word_pairs: (0..coordinates).map(|j| (j, j)).collect(),
    });
    for q in 0..shape.draws {
        let a = layout.word_range(twiddles).start + (q << 5);
        let b = layout.word_range(affine).start + (q << STRIDE) + COORD;
        words.copy_within(a..a + coordinates, b);
    }

    let w = &mut words[layout.word_range(affine)];
    for (i, &(a, b)) in folds.iter().enumerate() {
        Region::write_slot(w, SLOT_VARS, SHARED, 16 + i, a);
        Region::write_slot(w, SLOT_VARS, SHARED, 32 + i, b);
    }

    let mut reg = Region::new(affine, 7, SLOT_VARS);
    reg.packed_gf64_slots = (1 << 11) - 1;
    // Emit the equation and fill its fresh output from exactly the
    // same linear expressions. External wires remain independently bound.
    let mut assign = |common: bool, slot: usize, a: L, b: L, c: L| {
        let (start, count) = if common {
            (SHARED, 1)
        } else {
            (0, shape.draws)
        };
        for lane in start..start + count {
            let eval = |lin: &L| Region::eval_lin_words(lin, w, SLOT_VARS, lane);
            let value = eval(&a) * eval(&b) ^ eval(&c);
            Region::write_slot(w, SLOT_VARS, lane, slot, value);
        }
        reg.push_mul(start, count, a, b, c.with_same(slot as u32));
    };

    let subs = Subspaces::coset(FINAL_BITS + steps, steps + 1);
    let delta = |s, j| BinExt::from_gf64(subs.twiddle(s, j) ^ subs.twiddle(s, 0));
    let mut step = 0;
    let mut delta_slot = DELTA;
    for (stage, depth) in depths.into_iter().enumerate().take(shape.trees) {
        // Each output tree has 2^depth - 1 products. Align its root
        // to the shared port so reducing a fiber leaves only an unused gap.
        let mut next = OUT[stage] + 2 - (1 << depth);
        let mut prev = if stage == 0 { 0 } else { EXT[stage - 1] };
        for local in 0..depth {
            let bits = depth - local - 1;
            let width = 1 << bits;
            let alpha = shared(16 + step);
            let beta = shared(32 + step);
            // At pair u, y differs from y_base by the low bit of u
            // and the linear part of twiddle(step+1,u/2). At the last
            // pair y_base is the actual point, including leaf parity.
            let y = if bits == 0 { steps + stage } else { step + 1 };
            assign(
                false,
                PRODUCT + step,
                term(beta),
                term(packed(COORD + y)),
                L::zero(),
            );
            let n_delta = bits.saturating_sub(1);
            for bit in 0..n_delta {
                assign(
                    true,
                    delta_slot + bit,
                    term(beta),
                    L::constant(delta(step + 1, 1 << bit)),
                    L::zero(),
                );
            }

            for u in 0..width {
                let mut factor = L::constant(delta(step, u))
                    .with_term(alpha)
                    .with_term(packed(COORD + step))
                    .with_same((PRODUCT + step) as u32);
                if u & 1 != 0 {
                    factor = factor.with_term(beta);
                }
                for bit in 0..n_delta {
                    if (u >> (bit + 1)) & 1 != 0 {
                        factor = factor.with_term(shared(delta_slot + bit));
                    }
                }
                let src = |i: usize| {
                    if step == 0 {
                        packed(i)
                    } else {
                        T::same((prev + i) as u32)
                    }
                };
                let lo = term(src(2 * u));
                assign(
                    false,
                    next + u,
                    factor,
                    lo.clone().with_term(src(2 * u + 1)),
                    lo,
                );
            }
            delta_slot += n_delta;
            prev = next;
            next += width;
            step += 1;
        }
        debug_assert_eq!(prev, OUT[stage]);
    }
    debug_assert!(shape.trees < depths.len() || step == steps);
    debug_assert!(delta_slot <= DELTA + 16);
    spec.binext_regions.push(reg);
    Ok(())
}

#[test]
fn three_stage_affine_matches_native() {
    check_affine(false, [6, 4, 4], 27, 123);
}

#[test]
fn projected_affine_matches_native() {
    // 77 pair products + 12 beta*y + 12 shared delta products.
    check_affine(true, [6, 3, 3], 25, 101);
}

#[cfg(test)]
fn check_affine(compact: bool, depths: [usize; 3], domain: usize, rows: usize) {
    use dsig_binfield::{GF2_64, pcs::fold_pair};
    use dsig_slab::Bits;

    let layout = Layout::new(&[("route", 18), ("twiddles", 18), ("affine", 24)]).unwrap();
    let mut words = vec![0; layout.words()];
    let base = |name: &str| layout.word_range(layout.id(name).unwrap()).start;
    let mut rng = dsig_field::rng::SplitMix64::new(0x53465232);
    let mut sample = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
    let steps: usize = depths.iter().sum();
    let folds: Vec<_> = (0..steps).map(|_| (sample(), sample())).collect();
    let subs = Subspaces::coset(domain, steps + 1);
    let mut expected = vec![];
    for q in 0..DRAWS {
        let raw = match q {
            0 => 0,
            1 => u64::MAX,
            _ => rng.next_u64(),
        };
        words[base("route") + 32 * q] = raw;
        let mut pos = raw as usize & ((1 << (domain - depths[0])) - 1);
        let mut step = 0;
        let mut results = [BinExt::ZERO; 3];
        for (stage, depth) in depths.into_iter().enumerate() {
            let offset = base("affine") + (q << STRIDE) + payload(stage, 0);
            let mut fiber: Vec<_> = (0..1 << depth)
                .map(|i| {
                    if stage == 0 {
                        words[offset + i] = rng.next_u64();
                        BinExt::from_gf64(GF2_64(words[offset + i]))
                    } else {
                        let v = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
                        words[offset + 8 * i..offset + 8 * i + 5]
                            .copy_from_slice(&v.0.map(|x| x.0));
                        v
                    }
                })
                .collect();
            for _ in 0..depth {
                let pairs = fiber.len() / 2;
                let (a, b) = folds[step];
                for u in 0..pairs {
                    let j = pos * pairs + u;
                    fiber[u] = fold_pair(
                        fiber[2 * u],
                        fiber[2 * u + 1],
                        subs.twiddle(step, j),
                        subs.point(step + 1, j),
                        a,
                        b,
                    );
                }
                fiber.truncate(pairs);
                step += 1;
            }
            results[stage] = fiber[0];
            if stage + 1 < depths.len() {
                pos >>= depths[stage + 1];
            }
        }
        expected.push(results);
    }
    let mut spec = crate::transition::wrap::opening::empty();
    super::twiddle::build_for(&layout, &mut words, &mut spec, PathLayout::new(compact)).unwrap();
    let twiddles = layout.id("twiddles").unwrap();
    assert!(
        build_for(
            &layout,
            &mut words,
            &mut spec,
            &folds,
            twiddles,
            PathLayout::new(!compact)
        )
        .is_err()
    );
    build_for(
        &layout,
        &mut words,
        &mut spec,
        &folds,
        twiddles,
        PathLayout::new(compact),
    )
    .unwrap();
    spec.validate(&layout).unwrap();
    assert_eq!(spec.binext_regions.last().unwrap().rows.len(), rows);
    let affine = base("affine");
    for (q, results) in expected.into_iter().enumerate() {
        for (slot, expected) in OUT.into_iter().zip(results) {
            assert_eq!(
                Region::read_slot(&words[affine..], SLOT_VARS, q, slot),
                expected
            );
        }
    }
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
    let last = (DRAWS - 1) << STRIDE;
    for word in [
        ALPHA + 8 * (steps - 1),
        BETA,
        last + 63,
        last + COORD + steps + 2,
        last + 8 * EXT[1] + 5,
        last + 8 * OUT[2],
        (SHARED << STRIDE) + 8 * DELTA,
    ] {
        words[affine + word] ^= 1;
        assert!(check(&words).is_err(), "affine word {word}");
        words[affine + word] ^= 1;
    }
}

// Two tables' stage-0 folds combine by the index weights: on the table
// `combine` assigns, slot `combined(2)` of every draw holds
// `e_0 fold_0 + e_1 fold_1`, the rows and links hold, and they bind the
// weights, the other table's fold and the combination.
#[test]
fn folds_of_two_tables_combine_by_the_index_weights() {
    use dsig_binfield::GF2_64;
    use dsig_slab::Bits;

    let layout = Layout::new(&[("affine", 24), ("affine1", 24), ("d", 22)]).unwrap();
    let id = |name: &str| layout.id(name).unwrap();
    let start = |name: &str| layout.word_range(id(name)).start;
    let mut words = vec![0; layout.words()];
    let mut rng = dsig_field::rng::SplitMix64::new(0x666f_6c64);
    let mut sample = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
    let (draws, cell) = (DRAWS, 7000);
    let weights = [sample(), sample()];
    for (i, &w) in weights.iter().enumerate() {
        Region::write_slot(&mut words[start("d")..], 0, cell + i, 0, w);
    }
    let folds: Vec<[BinExt; 2]> = (0..draws).map(|_| [sample(), sample()]).collect();
    for (q, pair) in folds.iter().enumerate() {
        for (name, &v) in ["affine", "affine1"].into_iter().zip(pair) {
            Region::write_slot(&mut words[start(name)..], SLOT_VARS, q, OUT[0], v);
        }
    }
    let mut spec = crate::transition::wrap::opening::empty();
    let fibers = [id("affine"), id("affine1")];
    combine(&layout, &mut words, &mut spec, &fibers, (id("d"), cell), draws).unwrap();
    spec.validate(&layout).unwrap();
    for (q, pair) in folds.iter().enumerate() {
        assert_eq!(
            Region::read_slot(&words[start("affine")..], SLOT_VARS, q, combined(2)),
            weights[0] * pair[0] ^ weights[1] * pair[1]
        );
    }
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
    let last = (draws - 1) << STRIDE;
    for at in [
        start("d") + 8 * (cell + 1),
        start("affine1") + last + 8 * OUT[0],
        start("affine") + last + 8 * OUT[0],
        start("affine") + last + 8 * combined(2),
        start("affine") + (SHARED << STRIDE) + 8 * WEIGHT,
    ] {
        words[at] ^= 1;
        assert!(check(&words).is_err(), "unbound word {at}");
        words[at] ^= 1;
    }
    assert!(combine(&layout, &mut words, &mut spec, &fibers[..1], (id("d"), cell), draws).is_err());
}

//! Fold the child statement's public words inside a compact successor.
//! The caller binds STATIC_WORD to the claimed static correction in the
//! line fold. Pass the result of finish to standard_target::finish.
//! The pins come from the child, in the same order as the transcript.

use super::{
    standard_target::CORRECTION_WORD,
    standard_unified::{SEGMENT_VARS, Slots},
};
use crate::lean_piece::{PIN_GATE, Template, consts};
use crate::structured::RowBinExtRegion as Region;
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::{Layout, SegId};
use std::sync::OnceLock;

pub const VARS: usize = consts::PIN_VARS;
pub const STATIC_WORD: usize = 8 * consts::PIN_STATIC;

/// Compute static + alpha^(4 + number of finals) * beta_f * pins~(tau_r).
/// Only the registered width and count determine the equations. The rows
/// and links are `Dsig.Sheetpan.PinGate.template` at these parameters,
/// loaded from `descriptors/pin_gate.spg`.
/// `Dsig.Sheetpan.PinGateSound.piece_total` states that on every table
/// satisfying them the total lane holds this value.
#[allow(clippy::too_many_arguments)]
pub fn finish(
    layout: &Layout,
    main: SegId,
    seg: SegId,
    slots: &Slots,
    count: usize,
    static_correction: E,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<E, String> {
    let bits = slots.tau_r.len();
    let rows = slots.word_finals.len() + slots.be_finals.len();
    let sources = slots
        .tau_r
        .iter()
        .copied()
        .chain([slots.alpha_in, slots.beta_f]);
    if main == seg
        || words.len() != layout.words()
        || layout
            .segments()
            .get(main.0)
            .is_none_or(|s| s.vars != SEGMENT_VARS)
        || layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS)
        || slots.rho.len() != 27
        || !slots.bs_r_k.is_empty()
        || rows > 128
        || !(3..=32).contains(&bits)
        || !(1..=9600).contains(&count)
        || count as u64 > 1u64 << bits
        || sources.clone().any(|s| s >= 1 << (SEGMENT_VARS - 9))
    {
        return Err("invalid compact pin layout".into());
    }
    let w = &mut words[layout.word_range(seg)];
    w.fill(0);
    Region::write_slot(w, 0, consts::PIN_STATIC, 0, static_correction);
    let mut params = vec![count, rows, CORRECTION_WORD, slots.alpha_in, slots.beta_f, bits];
    params.extend(&slots.tau_r);
    let params: Vec<u64> = params.into_iter().map(|x| x as u64).collect();
    static TEMPLATE: OnceLock<Result<Template, String>> = OnceLock::new();
    TEMPLATE
        .get_or_init(|| Template::decode(PIN_GATE))
        .as_ref()
        .map_err(Clone::clone)?
        .piece(&params)?
        .install(layout, &[main, seg], words, spec)?;
    Ok(Region::read_slot(
        &words[layout.word_range(seg)],
        0,
        consts::PIN_TOTAL,
        0,
    ))
}

#[test]
fn compact_pin_target_matches_dense_mle() {
    use super::standard_unified::compact_pin_word;
    use crate::transition::join::wrap::opening::empty;
    use dsig_binfield::{BinTranscript, poly::eq_table};
    use dsig_slab::Bits;

    let layout = Layout::new(&[("main", SEGMENT_VARS), ("pins", VARS)]).unwrap();
    let main = layout.id("main").unwrap();
    let seg = layout.id("pins").unwrap();
    let mut t = BinTranscript::new(b"pin-mle-differential");
    for (count, bits, rows) in [
        (1, 3, 1),
        (7, 3, 12),
        (8, 3, 35),
        (9, 12, 128),
        (1337, 11, 52),
        (2302, 12, 41),
        (9600, 14, 128),
    ] {
        let mut slots = Slots {
            rho: vec![0; 27],
            alpha_in: 3840,
            beta_f: 3841,
            tau_r: (3842..3842 + bits).collect(),
            word_finals: vec![[0; 3]; 1],
            be_finals: vec![[0; 3]; rows - 1],
            ..Default::default()
        };
        let mut words = vec![0; layout.words()];
        let start = layout.word_range(main).start;
        let scratch = layout.word_range(seg).start;
        let mut digest = None;
        for mode in 0..4 {
            let alpha = match mode {
                1 => E::ZERO,
                2 => E::ONE,
                _ => t.challenge_ext(),
            };
            let beta = t.challenge_ext();
            let mut tau = t.challenge_exts(bits);
            if mode == 2 || mode == 3 {
                let index = if mode == 2 {
                    count - 1
                } else {
                    (1 << bits) - 1
                };
                for (j, x) in tau.iter_mut().enumerate() {
                    *x = E::from_bit((index >> j) & 1 != 0);
                }
            }
            let w = &mut words[layout.word_range(main)];
            Region::write_slot(w, 0, slots.alpha_in, 0, alpha);
            Region::write_slot(w, 0, slots.beta_f, 0, beta);
            for (&slot, &x) in slots.tau_r.iter().zip(&tau) {
                Region::write_slot(w, 0, slot, 0, x);
            }
            let mut sum = E::ZERO;
            for (i, v) in eq_table(&tau).into_iter().take(count).enumerate() {
                let pin = t.challenge_ext().0[0];
                w[compact_pin_word(i)] = pin.0;
                sum ^= v.mul_gf64(pin);
            }
            let correction = t.challenge_ext();
            let mut expected = sum * beta;
            for _ in 0..4 + rows {
                expected *= alpha;
            }
            expected ^= correction;

            let mut spec = empty();
            let actual = finish(
                &layout, main, seg, &slots, count, correction, &mut words, &mut spec,
            )
            .unwrap();
            assert_eq!(actual, expected, "count={count}, mode={mode}");
            // The full target circuit receives this value. The line
            // circuit independently binds the five static correction limbs.
            words[start + CORRECTION_WORD..start + CORRECTION_WORD + 5]
                .copy_from_slice(&expected.0.map(|x| x.0));
            let port = scratch + STATIC_WORD;
            spec.dynamic_positions.extend(port..port + 5);
            spec.validate(&layout).unwrap();
            assert_eq!(
                *digest.get_or_insert_with(|| spec.spec_digest()),
                spec.spec_digest()
            );
            let check = |words: &[u64]| {
                spec.check_witness(
                    &Bits {
                        layout: &layout,
                        words,
                    },
                    &correction.0.map(|x| x.0),
                )
            };
            check(&words).unwrap();
            if mode == 0 {
                let last = (count - 1) / 8;
                let mut faults = vec![
                    start + compact_pin_word(count - 1),
                    start + CORRECTION_WORD + 2,
                    start + slots.alpha_in * 8,
                    start + slots.beta_f * 8 + 3,
                    start + slots.tau_r[bits - 1] * 8,
                    scratch + 64 * last + (count - 1) % 8,
                    scratch + 64 * last + 8 + 1,
                    scratch + 64 * last + 8 + 7,
                    scratch + (8 * count.div_ceil(8)) * 8 + 4,
                    scratch + (8 * count.div_ceil(8)) * 8 + 6,
                    scratch + 8 * consts::PIN_TOTAL,
                    port,
                ];
                if count % 8 != 0 {
                    faults.push(scratch + 64 * last + 7);
                }
                for pos in faults {
                    words[pos] ^= 1;
                    assert!(
                        check(&words).is_err(),
                        "unconstrained count={count}, word={pos}"
                    );
                    words[pos] ^= 1;
                }
            }
        }
        slots.rho.pop();
        assert!(
            finish(
                &layout,
                main,
                seg,
                &slots,
                count,
                E::ZERO,
                &mut words,
                &mut empty()
            )
            .is_err()
        );
    }
}

/// The rows as `pin_gate.rs` wrote them by hand before they came from Lean,
/// kept only to compare the two registrations. Removed once compared.
#[cfg(test)]
mod hand {
    use super::super::{
        standard_target::CORRECTION_WORD,
        standard_unified::{SEGMENT_VARS, Slots, compact_pin_word},
    };
    use crate::structured::{
        LinkRangeRule, RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T,
    };
    use crate::unified::UnifiedStepSpec;
    use dsig_binfield::BinExt as E;
    use dsig_slab::{Layout, SegId};
    const VARS: usize = 23;
    const SLOTS: usize = 1 << (VARS - 9);
    // A single block at the end holds up to 32 challenges, two mixers,
    // the independently checked correction and the result.
    const TAU: usize = SLOTS - 64;
    const ALPHA: usize = TAU + 32;
    const BETA: usize = ALPHA + 1;
    const STATIC: usize = BETA + 1;
    const TOTAL: usize = STATIC + 1;
    #[allow(dead_code)]
    const STATIC_WORD: usize = 8 * STATIC;

    fn fixed(slot: usize) -> L {
        L::zero().with_term(T::fixed(0, 0, slot as u32))
    }

    // Emit and evaluate a*b+c on a range of lanes. The destination is a
    // fresh slot in each active lane, and every output has a canonical tail.
    #[allow(clippy::too_many_arguments)]
    fn assign(reg: &mut Region, w: &mut [u64], start: usize, count: usize, dst: u32, a: L, b: L, c: L) {
        for lane in start..start + count {
            let read = |v: &L| Region::eval_lin_words(v, w, reg.slot_vars, lane);
            let value = read(&a) * read(&b) ^ read(&c);
            Region::write_slot(w, reg.slot_vars, lane, dst as usize, value);
        }
        reg.push_mul(start, count, a, b, c.with_same(dst));
    }

    /// Compute static + alpha^(4 + number of finals) * beta_f * pins~(tau_r).
    /// Only the registered width and count determine the equations.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish(
        layout: &Layout,
        main: SegId,
        seg: SegId,
        slots: &Slots,
        count: usize,
        static_correction: E,
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
    ) -> Result<E, String> {
        let bits = slots.tau_r.len();
        let rows = slots.word_finals.len() + slots.be_finals.len();
        let sources = slots
            .tau_r
            .iter()
            .copied()
            .chain([slots.alpha_in, slots.beta_f]);
        if main == seg
            || words.len() != layout.words()
            || layout
                .segments()
                .get(main.0)
                .is_none_or(|s| s.vars != SEGMENT_VARS)
            || layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS)
            || slots.rho.len() != 27
            || !slots.bs_r_k.is_empty()
            || rows > 128
            || !(3..=32).contains(&bits)
            || !(1..=9600).contains(&count)
            || count as u64 > 1u64 << bits
            || sources.clone().any(|s| s >= 1 << (SEGMENT_VARS - 9))
        {
            return Err("invalid compact pin layout".into());
        }
        let src = layout.word_range(main).start;
        let start = layout.word_range(seg).start;
        words[layout.word_range(seg)].fill(0);

        // Eight base-field words occupy a single slot per group. Copy
        // directly from the recorder's five-word chunks, including any
        // incomplete last chunk, with no prover-selected source indices.
        let mut copy = |pairs: Vec<(usize, usize)>| {
            for &(a, b) in &pairs {
                words[start + b] = words[src + a];
            }
            spec.link_ranges.push(LinkRangeRule {
                src_seg: main,
                src_word_base: 0,
                src_stride_log: 0,
                dst_seg: seg,
                dst_word_base: 0,
                dst_stride_log: 0,
                count: 1,
                word_pairs: pairs,
            });
        };
        for i in (0..count).step_by(250) {
            copy(
                (i..(i + 250).min(count))
                    .map(|j| (compact_pin_word(j), 64 * (j / 8) + j % 8))
                    .collect(),
            );
        }
        copy(
            sources
                .enumerate()
                .flat_map(|(i, s)| {
                    let target = if i < bits { TAU + i } else { ALPHA + i - bits };
                    (0..5).map(move |j| (s * 8 + j, target * 8 + j))
                })
                .collect(),
        );

        let w = &mut words[layout.word_range(seg)];
        Region::write_slot(w, 0, STATIC, 0, static_correction);
        let packs = count.div_ceil(8);
        let mut leaves = Region::new(seg, VARS - 12, 3);
        leaves.packed_gf64_slots = 1;
        leaves.tail_lane_end = packs;
        for i in count..8 * packs {
            leaves.push_lin(
                packs - 1,
                1,
                L::zero().with_term(T::same_gf64(0, (i % 8) as u8)),
            );
        }
        // Pull three low coordinates through all groups in parallel.
        // In each lane the seven answers occupy slots 1..5, 5..7 and 7.
        for (k, (offset, n, out)) in [(0, 4, 1), (1, 2, 5), (5, 1, 7)].into_iter().enumerate() {
            let input = |slot: u32| {
                if k == 0 {
                    L::zero().with_term(T::same_gf64(0, slot as u8))
                } else {
                    L::same(slot)
                }
            };
            let r = L::zero().with_term(T::fixed(k as u32, 0, (TAU / 8) as u32));
            for j in 0..n {
                let lo = input(offset + 2 * j);
                let hi = input(offset + 2 * j + 1);
                assign(
                    &mut leaves,
                    w,
                    0,
                    packs,
                    out + j,
                    r.clone(),
                    lo.xor_with(&hi),
                    lo,
                );
            }
        }
        spec.binext_regions.push(leaves);

        // Interpret the remaining space as single-slot lanes. A stride
        // change packs the eight-way answers for successive binary folds.
        let mut upper = Region::new(seg, VARS - 9, 0);
        let mut first = 8 * packs;
        upper.tail_lane_start = first;
        spec.link_ranges.push(LinkRangeRule {
            src_seg: seg,
            src_word_base: 7 * 8,
            src_stride_log: 6,
            dst_seg: seg,
            dst_word_base: first * 8,
            dst_stride_log: 3,
            count: packs,
            word_pairs: (0..5).map(|i| (i, i)).collect(),
        });
        for i in 0..packs {
            let value = Region::read_slot(w, 3, i, 7);
            Region::write_slot(w, 0, first + i, 0, value);
        }

        let mut live = packs;
        for k in 3..bits {
            let dst = first + live;
            let delta = first as i32 - 2 * dst as i32;
            let lo = L::zero().with_term(T::child(0, 0, delta));
            if live >= 2 {
                let both = lo.clone().with_term(T::child(0, 0, delta + 1));
                assign(
                    &mut upper,
                    w,
                    dst,
                    live / 2,
                    0,
                    fixed(TAU + k),
                    both,
                    lo.clone(),
                );
            }
            // The high half of an odd pair is identically zero. Keep
            // folding even a singleton through all unused high variables.
            if live % 2 == 1 {
                assign(
                    &mut upper,
                    w,
                    dst + live / 2,
                    1,
                    0,
                    fixed(TAU + k),
                    lo.clone(),
                    lo,
                );
            }
            first = dst;
            live = live.div_ceil(2);
        }
        debug_assert_eq!(live, 1);

        // The first four scales belong to the prior claims. Multiplying
        // by selected Frobenius powers does not divide by the mixer.
        let mut scale = BETA;
        let mut next = first + 1;
        for bit in 0..8 {
            if (rows + 4) & (1 << bit) != 0 {
                let factor = L::zero().with_term(T::fixed(0, bit, ALPHA as u32));
                assign(&mut upper, w, next, 1, 0, fixed(scale), factor, L::zero());
                scale = next;
                next += 1;
            }
        }
        debug_assert!(next <= TAU);
        assign(
            &mut upper,
            w,
            TOTAL,
            1,
            0,
            fixed(first),
            fixed(scale),
            fixed(STATIC),
        );
        spec.binext_regions.push(upper);
        spec.link_ranges.push(LinkRangeRule {
            src_seg: seg,
            src_word_base: 8 * TOTAL,
            src_stride_log: 0,
            dst_seg: main,
            dst_word_base: CORRECTION_WORD,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..5).map(|j| (j, j)).collect(),
        });
        Ok(Region::read_slot(w, 0, TOTAL, 0))
    }

}

#[test]
fn lean_pin_rows_equal_the_hand_rows() {
    use crate::transition::join::wrap::opening::empty;
    use dsig_binfield::BinTranscript;
    let layout = Layout::new(&[("main", SEGMENT_VARS), ("pins", VARS)]).unwrap();
    let main = layout.id("main").unwrap();
    let seg = layout.id("pins").unwrap();
    let mut t = BinTranscript::new(b"pin-lean-hand");
    let mut compared = 0;
    for bits in 3..=14usize {
        for count in [1, 2, 7, 8, 9, 15, 16, 17, 250, 251, 499, 500, 1131, 1337, 2302, 4096, 9600] {
            if count as u64 > 1u64 << bits {
                continue;
            }
            for rows in [0, 1, 12, 35, 41, 52, 100, 128] {
                let slots = Slots {
                    rho: vec![0; 27],
                    alpha_in: 3840,
                    beta_f: 3841,
                    tau_r: (3842..3842 + bits).collect(),
                    word_finals: vec![[0; 3]; 1],
                    be_finals: vec![[0; 3]; rows.max(1) - 1],
                    ..Default::default()
                };
                let mut words = vec![0; layout.words()];
                let w = &mut words[layout.word_range(main)];
                for slot in 3840..3842 + bits {
                    Region::write_slot(w, 0, slot, 0, t.challenge_ext());
                }
                for i in 0..count {
                    w[super::standard_unified::compact_pin_word(i)] = t.challenge_ext().0[0].0;
                }
                let correction = t.challenge_ext();
                let mut other = words.clone();
                let (mut a, mut b) = (empty(), empty());
                let x = finish(&layout, main, seg, &slots, count, correction, &mut words, &mut a).unwrap();
                let y = hand::finish(&layout, main, seg, &slots, count, correction, &mut other, &mut b).unwrap();
                assert_eq!(x, y, "total bits={bits} count={count} rows={rows}");
                assert_eq!(a.spec_digest(), b.spec_digest(), "rows bits={bits} count={count} rows={rows}");
                assert_eq!(words, other, "assignment bits={bits} count={count} rows={rows}");
                compared += 1;
            }
        }
    }
    println!("compared {compared} registrations");
}

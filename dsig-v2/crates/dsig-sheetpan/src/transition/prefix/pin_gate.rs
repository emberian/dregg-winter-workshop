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

/// Compute static + alpha^(priors + number of finals) * beta_f * pins~(tau_r): the pins
/// share the link scale of the child's linear query, after its `priors` prior claims' and
/// its regions' scales.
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
    priors: usize,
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
        || !matches!(slots.rho.len(), 27 | 28)
        || !slots.bs_r_k.is_empty()
        || rows > 128
        || !(1..=8).contains(&priors)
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
    let mut params = vec![count, priors + rows, CORRECTION_WORD, slots.alpha_in, slots.beta_f, bits];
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
    use super::standard_claims::PRIORS;
    use super::standard_unified::compact_pin_word;
    use crate::transition::wrap::opening::empty;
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
            for _ in 0..PRIORS + rows {
                expected *= alpha;
            }
            expected ^= correction;

            let mut spec = empty();
            let actual = finish(
                &layout, main, seg, &slots, count, PRIORS, correction, &mut words, &mut spec,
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
                PRIORS,
                E::ZERO,
                &mut words,
                &mut empty()
            )
            .is_err()
        );
    }
}

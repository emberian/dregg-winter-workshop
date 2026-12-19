//! A child proof's contributions to the unified inner target.
//! The caller binds the correction at CORRECTION_WORD independently from
//! public matrix constants, dynamic pin weights and the transcript target.
//! The prior claims enter separately through standard_claims::finish.
use super::{
    standard_claims::{self, TARGET_WORD},
    standard_fft::{COEFFS_WORD, CW_WORD},
    standard_unified::{SEGMENT_VARS, Slots},
};
use crate::lean_piece::{TARGET, Template, consts};
use crate::structured::RowBinExtRegion as Region;
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::{Layout, SegId};
use std::sync::OnceLock;

const BASE: usize = consts::TARGET_BASE;
// One slot for the correction, five for lookup/FFT and link alignment,
// three per triple, one final multiplication by the prior scale and the
// `np - 1` products of its power.
const END: usize = 7900;
const MAX_TRIPLES: usize = consts::TARGET_MAX_TRIPLES;
/// The most prior claims a child may have here.
const MAX_PRIORS: usize = 8;
const _: () =
    assert!(BASE + 7 + 3 * MAX_TRIPLES + MAX_PRIORS - 1 <= END && END <= 1 << (SEGMENT_VARS - 9));
pub const CORRECTION_WORD: usize = BASE * 8;
/// The word of the lookup's indicator target, which the template reserves.
const IND_TARGET_WORD: usize = 8 * consts::BS_IND_TARGET_SLOT;

/// Run after the lookup and FFT final equations. The resulting field is
/// linked to the untrusted remainder consumed by the inner chain.
///
/// The rows are `Dsig.Sheetpan.Target.template` at these parameters, loaded
/// from `descriptors/target.spg`. `Dsig.Sheetpan.TargetSound.total_eq`
/// states that on every satisfying table the result is
/// `alpha^priors * acc + correction`, with `acc` the Horner accumulation of
/// the FFT and lookup values and the final triples, in the order passed
/// here: byte-extension finals last to first, then word finals last to
/// first. The child's `priors` prior claims take the powers below
/// (`standard_claims::finish`).
pub fn finish(
    layout: &Layout,
    main: SegId,
    claims: SegId,
    slots: &Slots,
    priors: usize,
    correction: E,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<E, String> {
    let n = slots.word_finals.len() + slots.be_finals.len();
    // These counts are fixed by the registered child and its recorder.
    // A missing lookup on an SFR2 transcript must never enable compact mode.
    let with_lookup = match (slots.rho.len(), slots.bs_r_k.len()) {
        (29, 14) => true,
        (27 | 28, 0) => false,
        _ => return Err("unsupported unified target profile".into()),
    };
    if words.len() != layout.words()
        || layout
            .segments()
            .get(main.0)
            .is_none_or(|s| s.vars != SEGMENT_VARS)
        || layout
            .segments()
            .get(claims.0)
            .is_none_or(|s| !standard_claims::fits(s.vars))
        || n > MAX_TRIPLES
        || !(1..=MAX_PRIORS).contains(&priors)
    {
        return Err("inner target layout".into());
    }
    Region::write_slot(&mut words[layout.word_range(main)], 0, BASE, 0, correction);
    let mut params = vec![
        u64::from(with_lookup),
        slots.alpha_in as u64,
        slots.gamma_w as u64,
        slots.gamma_be as u64,
        slots.bs_read as u64,
        slots.bs_t_val as u64,
        n as u64,
        slots.be_finals.len() as u64,
        (CW_WORD / 8) as u64,
        (COEFFS_WORD / 8) as u64,
        (IND_TARGET_WORD / 8) as u64,
        TARGET_WORD as u64,
        priors as u64,
    ];
    for cells in [&slots.be_finals, &slots.word_finals] {
        for triple in cells.iter().rev() {
            params.extend(triple.map(|x| x as u64));
        }
    }
    static TEMPLATE: OnceLock<Result<Template, String>> = OnceLock::new();
    TEMPLATE
        .get_or_init(|| Template::decode(TARGET))
        .as_ref()
        .map_err(Clone::clone)?
        .piece(&params)?
        .install(layout, &[main, claims], words, spec)?;
    // The template's last link carries the total to the claims segment.
    let result = spec.link_ranges.last().ok_or("target link")?.src_word_base / 8;
    Ok(Region::read_slot(&words[layout.word_range(main)], 0, result, 0))
}

#[test]
fn inner_target_matches_forward_powers() {
    compare_target(true);
}

#[test]
fn sfq1_target_skips_lookup_powers() {
    compare_target(false);
}

#[cfg(test)]
fn compare_target(with_lookup: bool) {
    use crate::transition::wrap::opening::empty;
    use dsig_binfield::BinTranscript;
    use dsig_slab::Bits;

    let layout = Layout::new(&[("main", SEGMENT_VARS), ("claims", standard_claims::VARS)]).unwrap();
    let main = layout.id("main").unwrap();
    let claims = layout.id("claims").unwrap();
    let mut tx = BinTranscript::new(b"sfr2/target-test");
    let mut cells = (0..35).map(|i| [5 + 3 * i, 6 + 3 * i, 7 + 3 * i]);
    let mut s = Slots {
        rho: vec![0; if with_lookup { 29 } else { 27 }],
        bs_r_k: if with_lookup { vec![0; 14] } else { vec![] },
        alpha_in: 0,
        gamma_w: 1,
        gamma_be: 2,
        bs_t_val: 3,
        bs_read: 4,
        word_finals: cells.by_ref().take(6).collect(),
        be_finals: cells.collect(),
        ..Default::default()
    };
    // One prior claim, and a child's five.
    for priors in [1, 5] {
        let mut template = None;
        for alpha in [tx.challenge_ext(), E::ZERO, E::ONE] {
            let mut words = vec![0; layout.words()];
            let w = &mut words[layout.word_range(main)];
            let end = [IND_TARGET_WORD / 8, CW_WORD / 8, COEFFS_WORD / 8];
            for i in (1..110).chain(end) {
                Region::write_slot(w, 0, i, 0, tx.challenge_ext());
            }
            Region::write_slot(w, 0, s.alpha_in, 0, alpha);
            let correction = tx.challenge_ext();
            // Compare to unified::verify_prefix's forward order, including
            // the link step between the region finals and lookup targets.
            let mut expected = correction;
            let mut scale = (0..priors).fold(E::ONE, |x, _| x * alpha);
            let read = |i| Region::read_slot(w, 0, i, 0);
            for (cells, g) in [(&s.word_finals, s.gamma_w), (&s.be_finals, s.gamma_be)] {
                let gamma = read(g);
                for &[a, b, c] in cells {
                    expected ^= scale * (read(a) ^ gamma * read(b) ^ gamma.square() * read(c));
                    scale *= alpha;
                }
            }
            scale *= alpha;
            let tail = [s.bs_t_val, s.bs_read, end[0], end[1], end[2]];
            let first = if with_lookup { 0 } else { 3 };
            for &i in &tail[first..] {
                expected ^= scale * read(i);
                scale *= alpha;
            }

            let mut spec = empty();
            let actual = finish(
                &layout, main, claims, &s, priors, correction, &mut words, &mut spec,
            )
            .unwrap();
            assert_eq!(actual, expected);
            let at = layout.word_range(claims).start + TARGET_WORD;
            words[at..at + 5].copy_from_slice(&expected.0.map(|x| x.0));
            spec.validate(&layout).unwrap();
            assert_eq!(
                *template.get_or_insert(spec.spec_digest()),
                spec.spec_digest()
            );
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
            let base = layout.word_range(main).start;
            for j in [
                at,
                base + CORRECTION_WORD,
                base + COEFFS_WORD,
                base + IND_TARGET_WORD,
                base + 8 * (BASE + 20),
            ] {
                // The term with the highest exponent is annihilated when alpha=0.
                if alpha == E::ZERO && j == base + COEFFS_WORD {
                    continue;
                }
                words[j] ^= 1;
                if j == base + IND_TARGET_WORD && !with_lookup {
                    check(&words).unwrap();
                } else {
                    assert!(check(&words).is_err());
                }
                words[j] ^= 1;
            }
        }
    }
    s.rho.resize(if with_lookup { 27 } else { 29 }, 0);
    let mut words = vec![0; layout.words()];
    assert!(finish(&layout, main, claims, &s, 5, E::ZERO, &mut words, &mut empty()).is_err());
}

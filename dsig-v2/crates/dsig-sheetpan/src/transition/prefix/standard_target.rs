//! SFR2 proof-dependent contribution to the unified inner target.
//! The caller binds the correction at CORRECTION_WORD independently from
//! public matrix constants, dynamic pin weights and the transcript target.
//! Four prior claims enter separately through standard_claims::finish.
use super::{
    standard_bs::{Gates, IND_TARGET_WORD, at, frob},
    standard_claims::{TARGET_WORD, VARS},
    standard_fft::{COEFFS_WORD, CW_WORD},
    standard_unified::{SEGMENT_VARS, Slots},
};
use crate::structured::{LinkRangeRule, RowBinExtRegion as Region};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::{Layout, SegId};

const BASE: usize = 7500;
// One slot for the correction, five for lookup/FFT and link alignment,
// three per triple and one final multiplication by the prior scale.
const END: usize = 7900;
const MAX_TRIPLES: usize = 128;
const _: () = assert!(BASE + 7 + 3 * MAX_TRIPLES <= END && END <= 1 << (SEGMENT_VARS - 9));
pub const CORRECTION_WORD: usize = BASE * 8;

/// Run after the lookup and FFT final equations. The resulting field is
/// linked to the untrusted remainder consumed by the inner chain.
pub fn finish(
    layout: &Layout,
    main: SegId,
    claims: SegId,
    slots: &Slots,
    correction: E,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<E, String> {
    let n = slots.word_finals.len() + slots.be_finals.len();
    if words.len() != layout.words()
        || layout
            .segments()
            .get(main.0)
            .is_none_or(|s| s.vars != SEGMENT_VARS)
        || layout
            .segments()
            .get(claims.0)
            .is_none_or(|s| s.vars != VARS)
        || n > MAX_TRIPLES
    {
        return Err("SFR2 inner target layout".into());
    }
    let w = &mut words[layout.word_range(main)];
    Region::write_slot(w, 0, BASE, 0, correction);
    let mut g = Gates::new(main, w, BASE + 1);
    let alpha = at(slots.alpha_in);

    // Reverse Horner expansion in the exact order of next_a(). SFR2 has
    // no RingFrob argument. The link coefficient is wholly in correction,
    // so reserve its exponent with a zero term.
    let mut acc = at(COEFFS_WORD / 8);
    for i in [
        CW_WORD / 8,
        IND_TARGET_WORD / 8,
        slots.bs_read,
        slots.bs_t_val,
    ] {
        acc = g.fma(alpha.clone(), acc, at(i));
    }
    acc = g.mul(alpha.clone(), acc);

    for (rows, gamma) in [
        (&slots.be_finals, at(slots.gamma_be)),
        (&slots.word_finals, at(slots.gamma_w)),
    ] {
        for &[a, b, c] in rows.iter().rev() {
            let inner = g.fma(gamma.clone(), at(c), at(b));
            let triple = g.fma(gamma.clone(), inner, at(a));
            acc = g.fma(alpha.clone(), acc, triple);
        }
    }
    // x^(2^2) = x^4. Neither mix needs inversion, even at zero.
    let result = g.next;
    g.fma(frob(slots.alpha_in, 2), acc, at(BASE));
    spec.binext_regions.push(g.row);
    spec.link_ranges.push(LinkRangeRule {
        src_seg: main,
        src_word_base: result * 8,
        src_stride_log: 0,
        dst_seg: claims,
        dst_word_base: TARGET_WORD,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..5).map(|j| (j, j)).collect(),
    });
    Ok(Region::read_slot(w, 0, result, 0))
}

#[test]
fn inner_target_matches_forward_powers() {
    use crate::transition::join::wrap::opening::empty;
    use dsig_binfield::BinTranscript;
    use dsig_slab::Bits;

    let layout = Layout::new(&[("main", SEGMENT_VARS), ("claims", VARS)]).unwrap();
    let main = layout.id("main").unwrap();
    let claims = layout.id("claims").unwrap();
    let mut tx = BinTranscript::new(b"sfr2/target-test");
    let mut cells = (0..35).map(|i| [5 + 3 * i, 6 + 3 * i, 7 + 3 * i]);
    let s = Slots {
        alpha_in: 0,
        gamma_w: 1,
        gamma_be: 2,
        bs_t_val: 3,
        bs_read: 4,
        word_finals: cells.by_ref().take(6).collect(),
        be_finals: cells.collect(),
        ..Default::default()
    };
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
        let mut scale = alpha.square().square();
        let read = |i| Region::read_slot(w, 0, i, 0);
        for (cells, g) in [(&s.word_finals, s.gamma_w), (&s.be_finals, s.gamma_be)] {
            let gamma = read(g);
            for &[a, b, c] in cells {
                expected ^= scale * (read(a) ^ gamma * read(b) ^ gamma.square() * read(c));
                scale *= alpha;
            }
        }
        scale *= alpha;
        for i in [s.bs_t_val, s.bs_read].into_iter().chain(end) {
            expected ^= scale * read(i);
            scale *= alpha;
        }

        let mut spec = empty();
        let actual = finish(&layout, main, claims, &s, correction, &mut words, &mut spec).unwrap();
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
            assert!(check(&words).is_err());
            words[j] ^= 1;
        }
    }
}

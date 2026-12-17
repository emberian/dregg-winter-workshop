//! One quotient fold of two projected claims over BinExt320.
//! Each vector ends in the projection challenge b and answer s. The rows
//! are `Dsig.Sheetpan.Line.template` (`descriptors/line.spg`), and
//! `Dsig.Sheetpan.LineSound.eqs` states what a satisfying table holds: the
//! equations `PanZk.Zkvm.LineFold.Rows` names. The enclosing verifier binds
//! the old claim, the fresh coordinates, correction and weight
//! (`Line.Bind`, `Line.Answers`), the transcript (including both
//! challenges and all quotient coefficients), and the outgoing claim
//! (`Line.Publish`). The final reader must still evaluate the registered
//! polynomial at the carried point.
use crate::lean_piece::{self, consts};
use crate::structured::RowBinExtRegion as Region;
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::{Layout, SegId};

/// A single extension slot per lane. All external offsets are in words,
/// relative to the segment, with stride eight and five live limbs. The
/// geometry is `Dsig.Sheetpan.Line`'s.
pub const VARS: usize = consts::LINE_VARS;
const WIDTH: usize = consts::LINE_CAP;
pub const OLD_WORD: usize = 8 * consts::LINE_OLD;
pub const FRESH_WORD: usize = 8 * consts::LINE_FRESH;
pub const OUT_WORD: usize = 8 * consts::LINE_OUT;
pub const QUOTIENT_WORD: usize = 8 * consts::LINE_QUOTIENT;
pub const T_WORD: usize = 8 * consts::LINE_T;
pub const CORRECTION_WORD: usize = 8 * consts::LINE_CORRECTION;
pub const WEIGHT_WORD: usize = 8 * consts::LINE_WEIGHT;
const LINE: usize = consts::LINE_ANSWER;
const HORNER: usize = consts::LINE_HORNER;

/// The width includes the final two fields b and s.
pub const fn fresh_b_word(width: usize) -> usize {
    FRESH_WORD + 8 * (width - 2)
}

/// Registration fixes both vector width and quotient length. For a
/// line degree bound D, supply D-1 coefficients in ascending order,
/// including high zeros. No coefficient or challenge selects a row.
/// Writes the fold's cells and installs its rows; returns the folded claim.
#[allow(clippy::too_many_arguments)]
pub fn build(
    layout: &Layout,
    seg: SegId,
    old: &[E],
    fresh: &[E],
    quotient: &[E],
    t: E,
    correction: E,
    weight: E,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Vec<E>, String> {
    if layout.segments().get(seg.0).is_none_or(|s| s.vars != VARS)
        || words.len() != layout.words()
        || !(2..=WIDTH).contains(&old.len())
        || fresh.len() != old.len()
        || quotient.len() >= WIDTH
    {
        return Err("invalid projected line layout".into());
    }
    let last = old.len() - 1;
    let q = quotient.len();
    // Every field interpolated at `t`; the answer is the interpolated
    // answer `line` corrected by t(t + 1) times the quotient at `t`, which
    // the Horner lanes accumulate from h_q = 0. The supplied fresh s is
    // kept even when the projection is false: the first row checks it.
    let mut out: Vec<_> = old
        .iter()
        .zip(fresh)
        .map(|(&a, &b)| a ^ t * (a ^ b))
        .collect();
    {
        let table = &mut words[layout.word_range(seg)];
        let mut put = |lane, value| Region::write_slot(table, 0, lane, 0, value);
        for (base, input) in [
            (OLD_WORD, old),
            (FRESH_WORD, fresh),
            (QUOTIENT_WORD, quotient),
        ] {
            for (i, &x) in input.iter().enumerate() {
                put(base / 8 + i, x);
            }
        }
        put(T_WORD / 8, t);
        put(CORRECTION_WORD / 8, correction);
        put(WEIGHT_WORD / 8, weight);
        put(LINE, out[last]);
        let mut value = E::ZERO;
        put(HORNER + q, value);
        for (i, &coefficient) in quotient.iter().enumerate().rev() {
            value = coefficient ^ t * value;
            put(HORNER + i, value);
        }
        out[last] ^= t * (t ^ E::ONE) * value;
        for (i, &v) in out.iter().enumerate() {
            put(OUT_WORD / 8 + i, v);
        }
    }
    static ROWS: std::sync::OnceLock<Result<lean_piece::Template, String>> = std::sync::OnceLock::new();
    let ps = [old.len() as u64, q as u64];
    lean_piece::install_with(&ROWS, lean_piece::LINE, &ps, layout, &[seg], words, spec)?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transition::wrap::opening::empty;
    use dsig_binfield::BinTranscript;
    use dsig_slab::Bits;

    #[test]
    fn line_gate_matches_direct_and_binds_every_active_input() {
        let layout = Layout::new(&[("line", VARS)]).unwrap();
        let seg = layout.id("line").unwrap();
        let mut tx = BinTranscript::new(b"line-gate-differential");
        let mut template = None;
        for t in [tx.challenge_ext(), E::ZERO, E::ONE] {
            // A cubic example H(x,b) = x + b * x² gives a closed form
            // quotient. The terminal test below never evaluates Q.
            let [x, y, a, b] = std::array::from_fn(|_| tx.challenge_ext());
            let h = |x: E, b: E| x ^ b * x * x;
            let old = [x, a, h(x, a)];
            let fresh = [y, b, h(y, b)];
            let delta2 = (x ^ y) * (x ^ y);
            let q = [b * delta2, (a ^ b) * delta2];
            let mut words = vec![0; layout.words()];
            let mut spec = empty();
            let result = build(
                &layout,
                seg,
                &old,
                &fresh,
                &q,
                t,
                y * y,
                y,
                &mut words,
                &mut spec,
            )
            .unwrap();
            let mx = x ^ t * (x ^ y);
            let mb = a ^ t * (a ^ b);
            assert_eq!(result, [mx, mb, h(mx, mb)]);
            assert_eq!(
                *template.get_or_insert_with(|| spec.spec_digest()),
                spec.spec_digest()
            );
            assert_eq!(spec.binext_regions[0].rows.len(), 6);
            spec.validate(&layout).unwrap();
            let check = |w: &[u64]| {
                spec.check_witness(
                    &Bits {
                        layout: &layout,
                        words: w,
                    },
                    &[],
                )
            };
            check(&words).unwrap();
            // At either endpoint the other point drops out of L(t).
            // Every active input is observable at a generic challenge.
            if t != E::ZERO && t != E::ONE {
                for (base, count) in [
                    (OLD_WORD, 3),
                    (FRESH_WORD, 3),
                    (OUT_WORD, 3),
                    (QUOTIENT_WORD, 2),
                    (T_WORD, 4),
                    (HORNER * 8, 3),
                ] {
                    for i in 0..count {
                        for limb in [0, 4, 7] {
                            let at = layout.word_range(seg).start + base + 8 * i + limb;
                            words[at] ^= 1;
                            assert!(check(&words).is_err(), "unbound word {at}");
                            words[at] ^= 1;
                        }
                    }
                }
            }
            // Change fresh s and recompute all dependent wires, even
            // when t=0 and the outgoing claim no longer uses fresh s.
            let mut bad = fresh;
            bad[2] ^= E::ONE;
            let mut other = empty();
            build(
                &layout,
                seg,
                &old,
                &bad,
                &q,
                t,
                y * y,
                y,
                &mut words,
                &mut other,
            )
            .unwrap();
            assert_eq!(spec.spec_digest(), other.spec_digest());
            assert!(check(&words).is_err());

            // A changed quotient with freshly filled wires is a valid
            // local fold. The terminal decision must still notice the
            // changed answer unless the challenge is an endpoint.
            let mut changed_quotient = empty();
            let out = build(
                &layout,
                seg,
                &old,
                &fresh,
                &[q[0] ^ E::ONE, q[1]],
                t,
                y * y,
                y,
                &mut words,
                &mut changed_quotient,
            )
            .unwrap();
            assert_eq!(spec.spec_digest(), changed_quotient.spec_digest());
            check(&words).unwrap();
            assert_eq!(out[2] == h(out[0], out[1]), t == E::ZERO || t == E::ONE);
        }
    }

    #[test]
    fn line_gate_uses_registered_shape() {
        let layout = Layout::new(&[("line", VARS)]).unwrap();
        let seg = layout.id("line").unwrap();
        let mut tx = BinTranscript::new(b"line-shape-test");
        let t = tx.challenge_ext();
        let correction = tx.challenge_ext();
        let weight = tx.challenge_ext();
        for (n, d) in [(2, 1), (193, 77), (WIDTH, WIDTH)] {
            let old = tx.challenge_exts(n);
            let mut fresh = tx.challenge_exts(n);
            fresh[n - 1] = weight ^ fresh[n - 2] * correction;
            let q = tx.challenge_exts(d - 1);
            let mut spec = empty();
            let mut words = vec![0; layout.words()];
            let result = build(
                &layout, seg, &old, &fresh, &q, t, correction, weight, &mut words, &mut spec,
            )
            .unwrap();
            spec.validate(&layout).unwrap();
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words: &words,
                },
                &[],
            )
            .unwrap();
            let mut power = E::ONE;
            let mut eval = E::ZERO;
            for v in q {
                eval ^= v * power;
                power *= t;
            }
            for j in 0..n {
                let mut want = old[j] * (E::ONE ^ t) ^ fresh[j] * t;
                if j + 1 == n {
                    want ^= (t * t ^ t) * eval;
                }
                assert_eq!(result[j], want);
                assert_eq!(
                    Region::read_slot(&words[layout.word_range(seg)], 0, OUT_WORD / 8 + j, 0),
                    want
                );
            }
        }
        for (a, b, q) in [(1, 1, 0), (2, 3, 1), (257, 257, 0), (2, 2, 256)] {
            let mut spec = empty();
            let mut words = vec![0; layout.words()];
            assert!(
                build(
                    &layout,
                    seg,
                    &vec![E::ZERO; a],
                    &vec![E::ZERO; b],
                    &vec![E::ZERO; q],
                    t,
                    correction,
                    weight,
                    &mut words,
                    &mut spec
                )
                .is_err()
            );
            assert!(spec.binext_regions.is_empty());
        }
    }
}

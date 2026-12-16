//! Binary reduction with the same six-coordinate projection as a single
//! UnifiedStepCo. Only the transcript that receives the two original
//! prefixes, boundaries and joint messages advances the live protocol.

use super::{LABEL_UNI_INNER, UnifiedError, UnifiedStepCo, UnifiedStepProof};
use crate::weight_sink::{Bound, Cross, WeightSink, finish};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_slab::{Bits, Claim, Layout};

type Inner = (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt);

pub(crate) fn binary_inner(
    words: &[u64],
    boundary: &[Claim],
    t: &mut BinTranscript,
    views: [(UnifiedStepCo<'_>, &Layout); 2],
    mix: impl FnOnce(&mut BinTranscript) -> (BinExt, Vec<BinExt>),
) -> Result<(Vec<UnifiedStepProof>, Inner), UnifiedError> {
    let half = words.len() / 2;
    if half == 0
        || views
            .iter()
            .any(|(_, layout)| layout.words() * 2 != words.len())
    {
        return Err(UnifiedError::Shape);
    }
    let (lo, hi) = words.split_at(half);
    let [(left, a), (right, b)] = views;
    let tables = [
        Bits {
            layout: a,
            words: lo,
        },
        Bits {
            layout: b,
            words: hi,
        },
    ];
    let mut replay = t.clone();
    let mut l = Cross::new(lo);
    let mut r = Cross::new(hi);
    let p = left.prove_prefix_into(&tables[0], t, &mut l)?;
    let q = right.prove_prefix_into(&tables[1], t, &mut r)?;
    let (m, coeffs) = mix(t);
    assert_eq!(coeffs.len(), boundary.len());
    let mut joint = l.join(r, words, m);
    for ((z, _), &c) in boundary.iter().zip(&coeffs) {
        joint.add_eq(z, c);
    }
    let (rounds, point) = joint.rounds(LABEL_UNI_INNER, t);

    // The same six challenges bind both children. Place each directly
    // into its half, with the mixer on the right child only. Equality
    // terms already span both views and have their own coefficients.
    let mut weights = vec![BinExt::ZERO; words.len()];
    let (lo, hi) = weights.split_at_mut(half);
    let a = left.prove_prefix_into(&tables[0], &mut replay, &mut Bound::new(&point, lo))?;
    let b = right.prove_prefix_into(&tables[1], &mut replay, &mut Bound::scaled(&point, hi, m))?;
    assert!(p == a && q == b, "nondeterministic binary prefix");
    let mut bound = Bound::new(&point, &mut weights);
    for ((z, _), c) in boundary.iter().zip(coeffs) {
        bound.add_eq(z, c);
    }
    let inner = finish(weights, words, LABEL_UNI_INNER, t, rounds, point);
    Ok((vec![p, q], inner))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::{StructWordLin, StructWordRegion, prove_quad_bits};
    use crate::unified::{UnifiedStepSpec, add_prior_claim};
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn joint_matches_dense_transcript() {
        let mut rng = SplitMix64::new(0x5d62);
        for vars in [14, 15, 16, 18] {
            let layout = Layout::new(&[("child", vars - 1)]).unwrap();
            let n = layout.words();
            let mut words: Vec<_> = (0..2 * n)
                .map(|i| match i % 6 {
                    1 => 0,
                    2 => u64::MAX,
                    _ => rng.next_u64(),
                })
                .collect();
            for lane in words.chunks_exact_mut(4) {
                lane[2] = lane[0] & lane[1];
            }
            let mut region = StructWordRegion::new(layout.id("child").unwrap(), vars - 9, 2);
            region.push_and(
                0,
                n / 4,
                StructWordLin::same(0),
                StructWordLin::same(1),
                StructWordLin::same(2),
            );
            let mut t = BinTranscript::new(b"stream joint");
            let mut boundary: Vec<_> = (0..4)
                .map(|_| (t.challenge_exts(vars), t.challenge_ext()))
                .collect();
            boundary[0].0[5..vars - 1].fill(BinExt::ZERO);
            boundary[1].0.fill(BinExt::ONE);
            boundary[2].0[vars - 1] = BinExt::ONE;
            boundary[3].0[vars - 1] = BinExt::ZERO;
            for (z, v) in &mut boundary {
                *v = mle_eval_bits(&words, z);
            }
            let mix = |t: &mut BinTranscript| {
                t.absorb_count(b"sheetpan/fan-in", boundary.len());
                for (z, v) in &boundary {
                    t.absorb_ext(b"sheetpan/boundary-point", z);
                    t.absorb_ext(b"sheetpan/boundary-value", &[*v]);
                }
                (t.challenge_ext(), t.challenge_exts(boundary.len()))
            };

            // Each prefix adds a local equality and overlapping word pins.
            // The right multiplier must affect both contributions.
            let spec = UnifiedStepSpec {
                word_regions: vec![region],
                binext_regions: vec![],
                link_ranges: vec![],
                link_triples: vec![],
                dynamic_positions: vec![0, n - 1, 0],
                min_link_dims: [0; 3],
                bshout: None,
                ring_frob: None,
                fft_gkr: None,
                transcript: None,
                squeeze: None,
            };
            let pins = [0, n].map(|k| [words[k], words[k + n - 1], words[k]]);
            let prior = [0, n].map(|k| {
                let z = t.challenge_exts(vars - 1);
                let v = mle_eval_bits(&words[k..k + n], &z);
                [(z, v)]
            });
            let view = |i: usize| UnifiedStepCo {
                spec: &spec,
                vk_digest: [i as u8; 50],
                dynamic_values: &pins[i],
                prior_claims: &prior[i],
            };
            let mut dense = t.clone();
            let views = std::array::from_fn(|i| (view(i), &layout));
            let (proofs, inner) = binary_inner(&words, &boundary, &mut t, views, mix).unwrap();

            let mut w = vec![BinExt::ZERO; 1 << vars];
            for (i, dst) in w.chunks_mut(n * 64).enumerate() {
                let table = Bits {
                    layout: &layout,
                    words: &words[i * n..(i + 1) * n],
                };
                assert_eq!(
                    view(i).prove_prefix_into(&table, &mut dense, dst).unwrap(),
                    proofs[i]
                );
            }
            let (m, coeffs) = mix(&mut dense);
            for x in &mut w[n * 64..] {
                *x *= m;
            }
            for ((z, _), c) in boundary.iter().zip(coeffs) {
                add_prior_claim(&mut w, z, c);
            }
            let expected = prove_quad_bits(w, &words, LABEL_UNI_INNER, &mut dense);
            assert_eq!(inner, expected);
            assert_eq!(inner.2, mle_eval_bits(&words, &inner.1));
            assert_eq!(t.challenge_ext(), dense.challenge_ext());
        }
    }
}

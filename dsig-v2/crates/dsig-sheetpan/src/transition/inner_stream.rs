//! Ordered multi-view reduction with the same six-coordinate projection as a single
//! UnifiedStepCo. Only the transcript that receives the original
//! prefixes, boundaries and joint messages advances the live protocol.

use super::{LABEL_UNI_INNER, UnifiedError, UnifiedStepCo, UnifiedStepProof};
use crate::weight_sink::{Bound, Cross, WeightSink, finish};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_slab::hidden::Tx;
use dsig_slab::{Bits, Claim, Layout};

type Inner = (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt);

pub(crate) fn binary_inner(
    words: &[u64],
    boundary: &[Claim],
    t: &mut BinTranscript,
    views: [(UnifiedStepCo<'_>, &Layout); 2],
    mix: impl FnOnce(&mut BinTranscript) -> (BinExt, Vec<BinExt>),
) -> Result<(Vec<UnifiedStepProof>, Inner), UnifiedError> {
    many_inner(words, boundary, t, &views, |tx| {
        let (m, c) = mix(tx);
        (vec![BinExt::ONE, m], c)
    })
}

/// The final coordinates choose a view. Apply the same mixer to each
/// view in both passes. Padded views have zero local weights. The shared
/// boundary still sees the entire table, including its padding.
pub(crate) fn many_inner(
    words: &[u64],
    boundary: &[Claim],
    t: &mut BinTranscript,
    views: &[(UnifiedStepCo<'_>, &Layout)],
    mix: impl FnOnce(&mut BinTranscript) -> (Vec<BinExt>, Vec<BinExt>),
) -> Result<(Vec<UnifiedStepProof>, Inner), UnifiedError> {
    let n = views.first().ok_or(UnifiedError::Shape)?.1.words();
    if n.checked_mul(views.len().next_power_of_two()) != Some(words.len())
        || views.iter().any(|(_, layout)| layout.words() != n)
    {
        return Err(UnifiedError::Shape);
    }
    let table = |i: usize| Bits {
        layout: views[i].1,
        words: &words[i * n..(i + 1) * n],
    };
    let mut replay = t.clone();
    let mut crosses = Vec::with_capacity(views.len());
    let mut proofs = Vec::with_capacity(views.len());
    for (i, (co, _)) in views.iter().enumerate() {
        let local = table(i);
        let mut cross = Cross::new(local.words);
        proofs.push(co.prove_prefix_into(&local, &mut Tx::plain(t), &mut cross)?);
        crosses.push(cross);
    }
    let (scales, coeffs) = mix(t);
    if scales.len() != views.len() || coeffs.len() != boundary.len() {
        return Err(UnifiedError::Shape);
    }
    let mut joint = Cross::new(words);
    for (i, child) in crosses.into_iter().enumerate() {
        joint.add_view(i, child, scales[i]);
    }
    for ((z, _), &c) in boundary.iter().zip(&coeffs) {
        joint.add_eq(z, c);
    }
    let (rounds, point) = joint.rounds(LABEL_UNI_INNER, &mut Tx::plain(t));
    let mut weights = vec![BinExt::ZERO; words.len()];
    for (i, (co, _)) in views.iter().enumerate() {
        let mut slice = Bound::scaled(&point, &mut weights[i * n..(i + 1) * n], scales[i]);
        if proofs[i] != co.prove_prefix_into(&table(i), &mut Tx::plain(&mut replay), &mut slice)? {
            return Err(UnifiedError::Shape);
        }
    }
    let mut bound = Bound::new(&point, &mut weights);
    for ((z, _), c) in boundary.iter().zip(coeffs) {
        bound.add_eq(z, c);
    }
    Ok((
        proofs,
        finish(weights, words, LABEL_UNI_INNER, &mut Tx::plain(t), rounds, point),
    ))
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
        for (count, vars) in [
            (2usize, 14),
            (2, 15),
            (2, 16),
            (2, 18),
            (1, 14),
            (3, 15),
            (4, 16),
            (5, 17),
        ] {
            let physical = count.next_power_of_two();
            let local = vars - physical.ilog2() as usize;
            let layout = Layout::new(&[("child", local)]).unwrap();
            let n = layout.words();
            let mut words: Vec<_> = (0..physical * n)
                .map(|i| match i % 6 {
                    1 => 0,
                    2 => u64::MAX,
                    _ => rng.next_u64(),
                })
                .collect();
            for lane in words.chunks_exact_mut(4) {
                lane[2] = lane[0] & lane[1];
            }
            let mut region = StructWordRegion::new(layout.id("child").unwrap(), local - 8, 2);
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
                let mut scales = vec![BinExt::ONE];
                scales.extend(t.challenge_exts(count - 1));
                (scales, t.challenge_exts(boundary.len()))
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
            let pins: Vec<_> = (0..count)
                .map(|i| {
                    let k = i * n;
                    [words[k], words[k + n - 1], words[k]]
                })
                .collect();
            let prior: Vec<_> = (0..count)
                .map(|i| {
                    let k = i * n;
                    let z = t.challenge_exts(local);
                    let v = mle_eval_bits(&words[k..k + n], &z);
                    [(z, v)]
                })
                .collect();
            let view = |i: usize| UnifiedStepCo {
                spec: &spec,
                vk_digest: [i as u8; 50],
                dynamic_values: &pins[i],
                prior_claims: &prior[i],
            };
            let mut dense = t.clone();
            let views: Vec<_> = (0..count).map(|i| (view(i), &layout)).collect();
            let (proofs, inner) = many_inner(&words, &boundary, &mut t, &views, mix).unwrap();

            let mut w = vec![BinExt::ZERO; 1 << vars];
            for (i, dst) in w.chunks_mut(n * 64).take(count).enumerate() {
                let table = Bits {
                    layout: &layout,
                    words: &words[i * n..(i + 1) * n],
                };
                assert_eq!(
                    view(i).prove_prefix_into(&table, &mut Tx::plain(&mut dense), dst).unwrap(),
                    proofs[i]
                );
            }
            let (m, coeffs) = mix(&mut dense);
            for (row, scale) in w.chunks_mut(n * 64).zip(m) {
                for x in row {
                    *x *= scale;
                }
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

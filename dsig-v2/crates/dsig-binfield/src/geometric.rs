//! Open a geometric combination of contiguous word strips as one packed-bit MLE claim.
//!
//! Number strips and words from zero. For `2^b` strips of `2^m` words let
//! `C_z[i] = sum_j z^j X[j, i]`. This is a monomial evaluation code. The
//! Lin–Chung–Han additive encodings in [Tensor ZODA](crate::zoda) use different
//! basis polynomials, so their coded rows cannot be substituted here directly.
//!
//! For `z != 1`, set `u_k = z^(2^k) / (1 + z^(2^k))` and
//! `D_b(z) = product_k (1 + z^(2^k))`. In characteristic two the equality
//! tensor at `u` has entry `z^j / D_b(z)` at index `j`. Apply the same identity
//! to the six low lane bits using `x = GF2_64(2)`, the polynomial basis element.
//! This works because bit `l` represents the coefficient of `x^l` in a word.
//!
//! ```text
//! MLE_word(C_z, r) = D_6(x) D_b(z) MLE_bit(X, u(x) || r || u(z)).
//! ```
//!
//! This is a change of evaluation point only. Protocols must bind the source,
//! dimensions and replies before sampling challenges, then verify the returned
//! claim. Sending coded words can reveal data.

use crate::{BinExt, GF2_64};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GeometricError {
    /// Strip count and width must be positive powers of two, with the bit count fitting in usize.
    Shape,
    /// At one, the all-ones vector of even length sums to zero and cannot be normalized.
    SingularPoint,
}

impl core::fmt::Display for GeometricError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Shape => "invalid geometric strip dimensions",
            Self::SingularPoint => "cannot project multiple strips at one",
        })
    }
}

impl std::error::Error for GeometricError {}

/// Evaluate at a base-field worker point. Each consecutive block of
/// `words.len() / strip_count` words is one strip. Zero selects the first
/// strip. One computes their XOR, even though a single normalized projection
/// at one only exists for a single strip.
pub fn geometric_strip(words: &[u64], strip_count: usize, a: GF2_64) -> Result<Vec<GF2_64>, GeometricError> {
    if !words.len().is_power_of_two()
        || !strip_count.is_power_of_two()
        || strip_count > words.len()
        || words.len().checked_mul(64).is_none()
    {
        return Err(GeometricError::Shape);
    }
    let width = words.len() / strip_count;
    let mut strips = words.chunks_exact(width).rev();
    let mut result: Vec<_> = strips
        .next()
        .ok_or(GeometricError::Shape)?
        .iter()
        .copied()
        .map(GF2_64)
        .collect();
    for strip in strips {
        for (v, &word) in result.iter_mut().zip(strip) {
            *v = *v * a ^ GF2_64(word);
        }
    }
    Ok(result)
}

// All coordinates are Frobenius powers of the first, so only one inverse is needed.
fn append_axis(point: &mut Vec<BinExt>, z: BinExt, bits: usize) -> BinExt {
    if bits == 0 {
        return BinExt::ONE;
    }
    let mut inv = (BinExt::ONE ^ z).inverse();
    let mut scale = BinExt::ONE;
    for _ in 0..bits {
        point.push(BinExt::ONE ^ inv);
        scale *= inv;
        inv = inv.square();
    }
    scale
}

/// Turn a claimed `MLE_word(C_z, inner_point) = projected_value` into
/// `(point, value)` for [`mle_eval_bits`](crate::poly::mle_eval_bits) on the
/// original words. The width is `2^inner_point.len()`. Coordinates are in
/// low-bit-first order within each axis, lanes first, then words, then strips.
///
/// For a base-field strip the value can be computed with
/// [`mle_eval_gf64`](crate::poly::mle_eval_gf64). An interpolated value at
/// an extension-field challenge is supported too. Reject `z = 1` for two
/// or more strips, since `D_b(1) = 0`. For one strip the strip axis is empty.
pub fn geometric_strip_claim(
    strip_count: usize,
    z: BinExt,
    inner_point: &[BinExt],
    projected_value: BinExt,
) -> Result<(Vec<BinExt>, BinExt), GeometricError> {
    let b = strip_count.trailing_zeros() as usize;
    if !strip_count.is_power_of_two() || 6 + inner_point.len() + b >= usize::BITS as usize {
        return Err(GeometricError::Shape);
    }
    if b > 0 && z == BinExt::ONE {
        return Err(GeometricError::SingularPoint);
    }
    let mut point = Vec::with_capacity(6 + inner_point.len() + b);
    let lane_scale = append_axis(&mut point, BinExt::from_gf64(GF2_64(2)), 6);
    point.extend_from_slice(inner_point);
    let strip_scale = append_axis(&mut point, z, b);
    Ok((point, projected_value * lane_scale * strip_scale))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::{mle_eval_bits, mle_eval_gf64};

    const WORDS: [u64; 8] = [1, 2, 4, 8, 1 << 63, 1 << 30, u64::MAX, 0x0123_4567_89ab_cdef];

    fn ext(i: u64) -> BinExt {
        BinExt([GF2_64(i), GF2_64(3), GF2_64(7), GF2_64(11), GF2_64(13)])
    }

    #[test]
    fn matches_direct_geometric_weights_across_shapes() {
        let coords = [ext(4), ext(33), ext(62)];
        for b in 0..=3 {
            let count = 1 << b;
            let r = &coords[..3 - b];
            for a in [GF2_64(0), GF2_64(2), GF2_64(0x8765_4321_0fed_cba9)] {
                let coded = geometric_strip(&WORDS, count, a).unwrap();
                for (i, &v) in coded.iter().enumerate() {
                    let direct: GF2_64 = (0..count)
                        .map(|j| GF2_64(WORDS[j * coded.len() + i]) * a.pow(j as u64))
                        .sum();
                    assert_eq!(v, direct);
                }
                let (p, v) = geometric_strip_claim(count, BinExt::from_gf64(a), r, mle_eval_gf64(&coded, r)).unwrap();
                assert_eq!(mle_eval_bits(&WORDS, &p), v);
            }
        }
    }

    #[test]
    fn extension_challenge_and_low_bit_order() {
        let z = ext(27);
        let r = [BinExt::ONE, BinExt::ZERO]; // word 1 of each four-word strip
        let value = BinExt::from_gf64(GF2_64(WORDS[1])) ^ z.mul_gf64(GF2_64(WORDS[5]));
        let (p, v) = geometric_strip_claim(2, z, &r, value).unwrap();
        assert_eq!(&p[6..8], &r);
        assert_eq!(p[8], z * (BinExt::ONE ^ z).inverse());
        assert_eq!(mle_eval_bits(&WORDS, &p), v);
        let (_, bad) = geometric_strip_claim(2, z, &r, value ^ BinExt::ONE).unwrap();
        assert_ne!(bad, v);
    }

    #[test]
    fn singular_projection_and_singleton() {
        let one = GF2_64(1);
        assert_eq!(geometric_strip(&[5, 7], 2, one).unwrap(), [GF2_64(2)]);
        assert_eq!(
            geometric_strip_claim(2, BinExt::ONE, &[], BinExt::ZERO),
            Err(GeometricError::SingularPoint)
        );
        let (point, value) = geometric_strip_claim(1, BinExt::ONE, &[], ext(42)).unwrap();
        assert_eq!(point.len(), 6);
        assert_eq!(geometric_strip_claim(1, BinExt::ZERO, &[], ext(42)), Ok((point, value)));
    }

    #[test]
    fn rejects_bad_dimensions() {
        for (source, count) in [
            (&WORDS[..], 0),
            (&WORDS[..], 3),
            (&WORDS[..], 16),
            (&WORDS[..3], 1),
            (&[][..], 1),
        ] {
            assert_eq!(geometric_strip(source, count, GF2_64(0)), Err(GeometricError::Shape));
        }
        for count in [0, 3, 1usize << (usize::BITS - 6)] {
            assert_eq!(
                geometric_strip_claim(count, BinExt::ZERO, &[], BinExt::ZERO),
                Err(GeometricError::Shape)
            );
        }
        assert_eq!(
            geometric_strip_claim(1, BinExt::ZERO, &[BinExt::ZERO; usize::BITS as usize], BinExt::ZERO),
            Err(GeometricError::Shape)
        );
    }
}

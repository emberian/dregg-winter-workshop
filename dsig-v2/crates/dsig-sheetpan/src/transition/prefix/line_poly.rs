//! Line restriction for a scalar public-query claim (x, b, s).
//! Interpolate in the binary subfield. The first two Newton nodes are
//! zero and one, so every subsequent Newton term contains T(T+1).
use dsig_binfield::{BinExt as E, GF2_64};
use dsig_field::par;

/// Ascending coefficients of the polynomial quotient of H(L(T)) + S(T)
/// by T(T+1), where L interpolates (x,b) and S interpolates the two s's.
/// The caller supplies a registered degree bound for H along any line.
/// The evaluator takes (x,b) and returns weight(x) + b * correction(x).
///
/// The affine S and both endpoint errors only affect the remainder.
/// Issuance therefore works for false endpoints too. The enclosing
/// protocol must bind both full claims and these coefficients before
/// drawing the merge challenge, and check the terminal scalar claim.
pub(super) fn prove(
    a: &[E],
    b: &[E],
    degree: usize,
    eval: impl Fn(&[E]) -> Result<E, String> + Sync,
) -> Result<Vec<E>, String> {
    if a.len() != b.len() || a.len() < 2 {
        return Err("incompatible line claims".into());
    }
    if degree < 2 {
        return Ok(vec![]);
    }
    let count = degree.checked_add(1).ok_or("line degree overflow")?;
    let width = count
        .checked_next_power_of_two()
        .ok_or("line degree overflow")?;
    let x = &a[..a.len() - 1];
    let delta: Vec<_> = x.iter().zip(b).map(|(&l, &r)| l ^ r).collect();
    if delta.iter().all(|&d| d == E::ZERO) {
        return Ok(vec![E::ZERO; degree - 1]);
    }

    // Reuse one line buffer per half. The two tasks share the existing
    // worker pool. Only the caller evaluates the final verifier query.
    let mut samples = vec![E::ZERO; count];
    let sample = |start: usize, out: &mut [E]| -> Result<(), String> {
        let mut point = vec![E::ZERO; x.len()];
        for (j, y) in out.iter_mut().enumerate() {
            let t = GF2_64((start + j) as u64);
            for ((p, &base), &d) in point.iter_mut().zip(x).zip(&delta) {
                *p = base ^ d.mul_gf64(t);
            }
            *y = eval(&point)?;
        }
        Ok(())
    };
    let half = count / 2;
    let (lo, hi) = samples.split_at_mut(half);
    let (left, right) = par::join(|| sample(0, lo), || sample(half, hi));
    left?;
    right?;

    // Divided differences on nodes 0..=degree. The denominator is the
    // XOR of node indices, so only width - 1 subfield inverses are needed.
    let mut inv = vec![GF2_64::ZERO; width];
    for (i, slot) in inv.iter_mut().enumerate().skip(1) {
        *slot = GF2_64(i as u64).inverse();
    }
    for step in 1..count {
        for j in (step..count).rev() {
            samples[j] = (samples[j] ^ samples[j - 1]).mul_gf64(inv[j ^ (j - step)]);
        }
    }

    // Drop the affine remainder; convert the remaining Newton series
    // to monomials in place by Q_i = c_i + (T + node_i) Q_{i+1}.
    for i in (2..degree).rev() {
        let t = GF2_64(i as u64);
        for j in i + 1..count {
            let v = samples[j].mul_gf64(t);
            samples[j - 1] ^= v;
        }
    }
    samples.drain(..2);
    Ok(samples)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTranscript;

    fn horner(coeffs: &[E], x: E) -> E {
        coeffs.iter().rev().fold(E::ZERO, |a, &c| x * a ^ c)
    }

    #[test]
    fn line_quotient_recovers_full_degree_and_discards_false_endpoints() {
        let mut t = BinTranscript::new(b"projected line interpolation");
        for degree in [2, 3, 7, 8, 15, 16, 77, 128, 149, 256] {
            let expected = t.challenge_exts(degree - 1);
            let [s0, s1] = [t.challenge_ext(), t.challenge_ext()];
            let eval = |p: &[E]| {
                let x = p[0];
                Ok(s0 ^ x * (s0 ^ s1) ^ x * (x ^ E::ONE) * horner(&expected, x))
            };
            let a = [E::ZERO, s0];
            let b = [E::ONE, s1];
            let q = prove(&a, &b, degree, eval).unwrap();
            assert_eq!(q, expected);
            assert_eq!(
                prove(&[E::ZERO, s0 ^ E::ONE], &b, degree, eval).unwrap(),
                expected
            );
            let r = t.challenge_ext();
            let y = s0 ^ r * (s0 ^ s1) ^ r * (r ^ E::ONE) * horner(&q, r);
            assert_eq!(y, eval(&[r]).unwrap());
            assert_ne!(y ^ E::ONE ^ r, eval(&[r]).unwrap());
        }
    }

    #[test]
    fn line_quotient_preserves_arbitrary_lift_coordinates() {
        let mut t = BinTranscript::new(b"projected lifted query");
        let h = |p: &[E]| {
            assert_eq!(p.len(), 4);
            Ok((p[0] ^ E::ONE) * p[1] * p[2] ^ p[3] * (p[0] * p[2] ^ p[1]))
        };
        let mut a = t.challenge_exts(4);
        let mut b = t.challenge_exts(4);
        a[1] = a[0].square();
        b[1] = b[0].square();
        a.push(h(&a).unwrap());
        b.push(h(&b).unwrap());
        let q = prove(&a, &b, 12, h).unwrap();
        assert_eq!(q.len(), 11);
        assert!(q[2..].iter().all(|&x| x == E::ZERO));
        for r in t.challenge_exts(9) {
            let p: Vec<_> = a.iter().zip(&b).map(|(&l, &h)| l ^ r * (l ^ h)).collect();
            assert_ne!(p[1], p[0].square());
            assert_eq!(h(&p[..4]).unwrap(), p[4] ^ r * (r ^ E::ONE) * horner(&q, r));
        }
        assert_eq!(prove(&a, &a, 4, h).unwrap(), vec![E::ZERO; 3]);
        assert!(prove(&a, &b[1..], 4, h).is_err());
        assert!(prove(&a, &b, 4, |_| Err("rejected query".into())).is_err());
        assert!(prove(&a, &b, 1, h).unwrap().is_empty());
    }
}

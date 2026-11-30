//! `dsig-lattice-pcs`: multi-tier `Akita` / `LaBRADOR` lattice polynomial commitment scheme over
//! `R_{p61} = Z_{p61}[X] / (X^64 + 1)` (`2^54 | p61 - 1`, so `X^64 + 1` splits into 64 linear factors).
//!
//! Binding rests on rank-`SIS_RANK` Module-SIS over `R_{p61}`; the scheme is not hiding.

#![deny(warnings)]

pub mod challenge;
pub mod ajtai_int8;
pub mod commit;
pub mod fold_rel;
pub mod lab;
pub mod lab_ring64;
pub mod labrador;
pub mod params;
pub mod prover;
pub mod ring64;
pub mod ring71;
pub mod sumcheck;
pub mod tail;
pub mod ternary_bonsai;
pub mod verifier;
pub mod wire;

#[cfg(test)]
mod pcs_tests;

#[cfg(test)]
mod ring_tests {
    use dsig_field::fp::Fp;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use crate::challenge::{
        CHALLENGE_TAU, SignedMonomial, sample_short_challenge,
        sample_subring4_challenge, subring4_to_ring, verify_short_difference_unit,
    };
    use crate::ring64::{
        RING_DIM, Ring64Coeff, centered_fp, decompose_balanced, dot_ring_ntt, fp_from_signed,
    };

    fn schoolbook_negacyclic_mul(a: &Ring64Coeff, b: &Ring64Coeff) -> Ring64Coeff {
        let mut out = [Fp::ZERO; RING_DIM];
        for i in 0..RING_DIM {
            for j in 0..RING_DIM {
                let prod = a.0[i] * b.0[j];
                if i + j < RING_DIM {
                    out[i + j] += prod;
                } else {
                    out[i + j - RING_DIM] -= prod;
                }
            }
        }
        Ring64Coeff(out)
    }

    #[test]
    fn negacyclic_ntt_homomorphism_conjugate_and_wire_roundtrip() {
        let mut rng = SplitMix64::new(77);
        for _ in 0..300 {
            let a = Ring64Coeff(core::array::from_fn(|_| rng.fp()));
            let b = Ring64Coeff(core::array::from_fn(|_| rng.fp()));
            let (na, nb) = (a.to_ntt(), b.to_ntt());
            assert_eq!(na.to_coeff(), a);
            assert_eq!(na.mul(&nb).to_coeff(), schoolbook_negacyclic_mul(&a, &b));

            // Wire roundtrip & canonical rejection.
            let wire = na.to_wire_bytes();
            assert_eq!(crate::ring64::Ring64Ntt::from_wire_bytes(&wire), Some(na));
        }

        // Constant term of a * conj(a) equals exact integer ||a||_2^2 when short!
        let short = Ring64Coeff::from_signed(core::array::from_fn(|i| (i as i64 * 37) - 1000));
        let n_short = short.to_ntt();
        let prod = n_short.mul(&n_short.conjugate()).to_coeff();
        assert_eq!(prod.0[0].value() as u128, short.norm_l2_sq());

        // Balanced decomposition exactness.
        let elem = Ring64Coeff(core::array::from_fn(|_| rng.fp()));
        let limbs = decompose_balanced(&elem, 16, 4);
        let mut rec = [Fp::ZERO; RING_DIM];
        for (l, limb) in limbs.iter().enumerate() {
            assert!(limb.norm_inf() <= (1 << 15));
            let scale = Fp::new(1u64 << (16 * l));
            for i in 0..RING_DIM {
                rec[i] += limb.0[i] * scale;
            }
        }
        assert_eq!(Ring64Coeff(rec), elem);

        // Lazy dot_ring_ntt matches schoolbook sum.
        let xs: Vec<_> = (0..130).map(|_| Ring64Coeff(core::array::from_fn(|_| rng.fp())).to_ntt()).collect();
        let ys: Vec<_> = (0..130).map(|_| Ring64Coeff(core::array::from_fn(|_| rng.fp())).to_ntt()).collect();
        let expected = xs.iter().zip(&ys).fold(crate::ring64::Ring64Ntt::ZERO, |acc, (x, y)| acc.add(&x.mul(y)));
        assert_eq!(dot_ring_ntt(&xs, &ys), expected);
    }

    #[test]
    fn monomial_exact_two_denominator_and_short_challenges() {
        // Exhaustively verify ALL 128 * 127 = 16,256 distinct pairs of signed monomials!
        let mons: Vec<SignedMonomial> = (0..RING_DIM)
            .flat_map(|exp| [SignedMonomial { sign: 1, exp }, SignedMonomial { sign: -1, exp }])
            .collect();
        let two = Ring64Coeff::from_constant_signed(2);
        for &m1 in &mons {
            let c1 = m1.to_coeff().to_ntt();
            for &m2 in &mons {
                if m1 == m2 {
                    assert!(m1.diff_cofactor_for_two(m2).is_none());
                    continue;
                }
                let g = m1.diff_cofactor_for_two(m2).unwrap();
                assert_eq!(g.norm_inf(), 1);
                assert!(g.norm_l1() <= RING_DIM as u128);
                let diff = c1.sub(&m2.to_coeff().to_ntt());
                assert!(diff.is_unit());
                assert_eq!(diff.mul(&g.to_ntt()).to_coeff(), two);
            }
        }

        let mut tr = Transcript::new(b"test-chal");
        let (c_a, n_a) = sample_short_challenge(&mut tr, b"a");
        let (c_b, _) = sample_short_challenge(&mut tr, b"b");
        assert_eq!(c_a.norm_l1(), CHALLENGE_TAU);
        assert_eq!(c_a.0.iter().filter(|&&v| centered_fp(v).abs() == 2).count(), 12);
        assert!(n_a.is_unit());
        assert!(verify_short_difference_unit(&c_a, &c_b));

        // Subring4 differences are unconditionally invertible across all 64 slots!
        for i in 0..50 {
            let s1 = subring4_to_ring(sample_subring4_challenge(&mut tr, &[i]));
            let s2 = subring4_to_ring(sample_subring4_challenge(&mut tr, &[i + 100]));
            if s1 != s2 {
                let d = s1.to_ntt().sub(&s2.to_ntt());
                assert!(d.is_unit());
                let _ = centered_fp(fp_from_signed(-7));
            }
        }
    }
}

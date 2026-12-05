//! Zero-knowledge sanity checks with a control that must fail.
//!
//! Two witnesses with the same claim: the all-zero table `A` and a dense random table `D` with
//! `D(1, x') = -D(0, x')`, both claimed at a point whose first coordinate is `1/2`, where
//! `D(z) = (A(z') - A(z')) / 2 = 0` as well. With zero knowledge, the opened initial symbols and
//! the scalar messages (out-of-domain answers, initial sumcheck coefficients) of both must look
//! uniform and alike; without it, `A` opens to all zeros, which the same statistic flags.

use dsig_field::fp::P;
use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::domain::{encode, mobius};
use dsig_whir::{WhirParams, WhirProof, commit, open, verify};

const N: usize = 12;
const BINS: usize = 16;

fn claim_point(rng: &mut XofRng) -> Vec<Ext5> {
    let mut z: Vec<Ext5> = (0..N).map(|_| rng.ext5()).collect();
    z[0] = Ext5::from_base(Fp::TWO.inverse());
    z
}

fn antisymmetric(rng: &mut XofRng) -> Vec<Fp> {
    let mut d = vec![Fp::ZERO; 1 << N];
    for j in 0..1 << (N - 1) {
        let v = rng.fp();
        d[2 * j] = v;
        d[2 * j + 1] = -v;
    }
    d
}

fn bin(v: Fp) -> usize {
    (v.value() as u128 * BINS as u128 / P as u128) as usize
}

fn chi_square_uniform(h: &[u64; BINS]) -> f64 {
    let total: u64 = h.iter().sum();
    let e = total as f64 / BINS as f64;
    h.iter().map(|&o| (o as f64 - e).powi(2) / e).sum()
}

fn chi_square_two_sample(a: &[u64; BINS], b: &[u64; BINS]) -> f64 {
    let (na, nb) = (a.iter().sum::<u64>() as f64, b.iter().sum::<u64>() as f64);
    a.iter()
        .zip(b)
        .filter(|(x, y)| **x + **y > 0)
        .map(|(&x, &y)| {
            let (x, y) = (x as f64, y as f64);
            let d = x * (nb / na).sqrt() - y * (na / nb).sqrt();
            d * d / (x + y)
        })
        .sum()
}

/// Histograms of opened initial symbols and of scalar-message limbs over `runs` fresh
/// commitments and openings of `evals`.
fn sample(evals: &[Fp], z: &[Ext5], zk: bool, runs: usize, seed: u8) -> ([u64; BINS], [u64; BINS], Vec<WhirProof>) {
    let params = WhirParams::new(N, zk).unwrap();
    let claim = vec![(z.to_vec(), mle_eval_base(evals, z))];
    let (mut opened, mut scalars) = ([0u64; BINS], [0u64; BINS]);
    let mut proofs = Vec::new();
    for run in 0..runs {
        let mut rng = XofRng::from_seed([seed, run as u8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]);
        let (commitment, state) = commit(&params, evals, &mut rng);
        let proof = open(&params, state, &claim, &mut Transcript::new(b"zk")).unwrap();
        assert_eq!(verify(&params, &commitment, &claim, &proof, &mut Transcript::new(b"zk")), Ok(()));
        for v in &proof.rounds[0].opening.base {
            opened[bin(*v)] += 1;
        }
        let msgs = proof.ood.iter().chain(proof.rounds[0].sumcheck.iter().flatten());
        for e in msgs {
            for limb in e.0 {
                scalars[bin(limb)] += 1;
            }
        }
        proofs.push(proof);
    }
    (opened, scalars, proofs)
}

#[test]
fn equal_claims_give_indistinguishable_uniform_views() {
    let mut rng = XofRng::from_seed([1; 32]);
    let z = claim_point(&mut rng);
    let zero = vec![Fp::ZERO; 1 << N];
    let dense = antisymmetric(&mut rng);
    assert_eq!(mle_eval_base(&dense, &z), Ext5::ZERO);
    assert_eq!(mle_eval_base(&zero, &z), Ext5::ZERO);

    let (oa, sa, _) = sample(&zero, &z, true, 6, 1);
    let (od, sd, proofs) = sample(&dense, &z, true, 6, 2);
    // df = 15: P[chi^2 > 60] < 1e-6.
    for (name, h) in [("opened A", &oa), ("opened D", &od), ("scalars A", &sa), ("scalars D", &sd)] {
        let x = chi_square_uniform(h);
        assert!(x < 60.0, "{name}: chi^2 = {x:.1} {h:?}");
    }
    assert!(chi_square_two_sample(&oa, &od) < 60.0);
    assert!(chi_square_two_sample(&sa, &sd) < 60.0);

    // The opened symbols of D are not symbols of D's unblinded codeword on the same domain.
    let mut coeffs = dense.clone();
    mobius(&mut coeffs);
    let log_domain = WhirParams::new(N, true).unwrap().schedule.rounds[0].log_domain;
    let mut plain: Vec<u64> = encode(&coeffs, log_domain).iter().map(|v| v.value()).collect();
    plain.sort_unstable();
    let hits = proofs
        .iter()
        .flat_map(|p| &p.rounds[0].opening.base)
        .filter(|v| plain.binary_search(&v.value()).is_ok())
        .count();
    assert_eq!(hits, 0);
}

/// The control: without zero knowledge the same statistic separates the two witnesses, and
/// the opened symbols are exactly plain codeword symbols.
#[test]
fn control_without_zero_knowledge_is_distinguishable() {
    let mut rng = XofRng::from_seed([1; 32]);
    let z = claim_point(&mut rng);
    let zero = vec![Fp::ZERO; 1 << N];
    let dense = antisymmetric(&mut rng);
    let (oa, sa, _) = sample(&zero, &z, false, 2, 3);
    let (od, _, proofs) = sample(&dense, &z, false, 2, 4);
    assert!(chi_square_uniform(&oa) > 1000.0);
    assert!(chi_square_uniform(&sa) > 100.0);
    assert!(chi_square_two_sample(&oa, &od) > 1000.0);
    let mut coeffs = dense;
    mobius(&mut coeffs);
    let log_domain = WhirParams::new(N, false).unwrap().schedule.rounds[0].log_domain;
    let mut plain: Vec<u64> = encode(&coeffs, log_domain).iter().map(|v| v.value()).collect();
    plain.sort_unstable();
    assert!(proofs.iter().flat_map(|p| &p.rounds[0].opening.base).all(|v| plain.binary_search(&v.value()).is_ok()));
}

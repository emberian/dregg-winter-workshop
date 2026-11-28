//! Unit and adversarial `#tooth` soundness tests for `dsig-ring-switch`.

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::fp::P;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, Transcript, poly};
use dsig_ring_switch::params::commit_raw_unchecked;
use dsig_ring_switch::prover::prove_with_aux_columns;
use dsig_ring_switch::tables::{
    beta_lambda_table, eval_beta_lambda_mle, eval_p2_mle, mul_x_binext, mul_y_binext,
};
use dsig_ring_switch::{
    RingSwitchClaim, RingSwitchError, RingSwitchParams, commit_bits, prove_ring_switch,
    verify_ring_switch,
};

fn rand_binext(rng: &mut SplitMix64) -> BinExt {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

fn eval_bin_bits(bits: &[u8], r_bin: &[BinExt]) -> BinExt {
    let eq = dsig_binfield::poly::eq_table(r_bin);
    bits.iter()
        .zip(&eq)
        .filter(|&(&b, _)| b != 0)
        .fold(BinExt::ZERO, |acc, (_, &e)| acc ^ e)
}

fn sample_instance(log_n: usize, seed: u64) -> (RingSwitchParams, Vec<u8>, RingSwitchClaim) {
    let params = RingSwitchParams::new(log_n).unwrap();
    let mut rng = SplitMix64::new(seed);
    let n = 1usize << log_n;
    let bits: Vec<u8> = (0..n).map(|_| (rng.next_u64() & 1) as u8).collect();
    let fp_bits: Vec<Fp> = bits.iter().map(|&b| Fp::new(b as u64)).collect();
    let r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
    let v_p = poly::mle_eval_base(&fp_bits, &r_p);
    let r_bin: Vec<BinExt> = (0..log_n).map(|_| rand_binext(&mut rng)).collect();
    let v_bin = eval_bin_bits(&bits, &r_bin);
    (params, bits, RingSwitchClaim { r_p, v_p, r_bin, v_bin })
}

#[test]
fn table_algebra_matches_binext_multiplication() {
    let mut rng = SplitMix64::new(101);
    let z = rand_binext(&mut rng);
    let mut yd = z;
    for d in 0..5 {
        let mut cur = yd;
        for b in 0..64 {
            assert_eq!(cur, z * BinExt::basis(64 * d + b));
            cur = mul_x_binext(cur);
        }
        yd = mul_y_binext(yd);
    }
    let r_v: Vec<BinExt> = (0..3).map(|_| rand_binext(&mut rng)).collect();
    let lambda: Vec<Ext5> = (0..320).map(|_| rng.ext5()).collect();
    let w_tab = beta_lambda_table(&r_v, &lambda);
    let pt_t: Vec<Ext5> = (0..9).map(|_| rng.ext5()).collect();
    let pt_v: Vec<Ext5> = (0..3).map(|_| rng.ext5()).collect();
    let mut pt_all = pt_t.clone();
    pt_all.extend_from_slice(&pt_v);
    assert_eq!(poly::mle_eval(&w_tab, &pt_all), eval_beta_lambda_mle(&r_v, &lambda, &pt_t, &pt_v));
    let mut p2_tab = vec![Ext5::ZERO; 512 * 8];
    for v in 0..4usize {
        let scale = Fp::TWO * Fp::new(8).pow(v as u64);
        for t in 0..320 {
            p2_tab[t + 512 * v] = lambda[t] * scale;
        }
    }
    assert_eq!(poly::mle_eval(&p2_tab, &pt_all), eval_p2_mle(&lambda, 4, &pt_t, &pt_v));
}

#[test]
fn completeness_and_hvzk_blinding() {
    for log_n in [6, 10] {
        let (params, bits, claim) = sample_instance(log_n, 200 + log_n as u64);
        let mut rng1 = XofRng::from_seed([11; 32]);
        let (comm1, st1) = commit_bits(&params, &bits, &mut rng1).unwrap();
        let proof1 =
            prove_ring_switch(&params, &comm1, st1, &claim, &mut rng1, &mut Transcript::new(b"rs"))
                .unwrap();
        assert_eq!(
            verify_ring_switch(&params, &comm1, &claim, &proof1, &mut Transcript::new(b"rs")),
            Ok(())
        );
        let mut rng2 = XofRng::from_seed([22; 32]);
        let (comm2, st2) = commit_bits(&params, &bits, &mut rng2).unwrap();
        let proof2 =
            prove_ring_switch(&params, &comm2, st2, &claim, &mut rng2, &mut Transcript::new(b"rs"))
                .unwrap();
        assert_eq!(
            verify_ring_switch(&params, &comm2, &claim, &proof2, &mut Transcript::new(b"rs")),
            Ok(())
        );
        assert_ne!(comm1, comm2);
        assert_ne!(proof1.b_blinded_eval, proof2.b_blinded_eval);
        assert_ne!(proof1.bridge_u0, proof2.bridge_u0);
    }
}

#[test]
fn tooth_tampered_claims_and_bridge_rejected() {
    let (params, bits, claim) = sample_instance(8, 303);
    let mut rng = XofRng::from_seed([33; 32]);
    let (comm, st) = commit_bits(&params, &bits, &mut rng).unwrap();
    let proof =
        prove_ring_switch(&params, &comm, st, &claim, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();

    // Flipping even bit 319 of v_bin must reject both against existing proof and re-proved false claim.
    let mut bad_bin = claim.clone();
    bad_bin.v_bin ^= BinExt::basis(319);
    assert!(verify_ring_switch(&params, &comm, &bad_bin, &proof, &mut Transcript::new(b"rs")).is_err());
    let (comm_b, st_b) = commit_bits(&params, &bits, &mut rng).unwrap();
    let lying_proof =
        prove_ring_switch(&params, &comm_b, st_b, &bad_bin, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();
    assert_eq!(
        verify_ring_switch(&params, &comm_b, &bad_bin, &lying_proof, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::SumcheckStage2)
    );

    let mut bad_vp = claim.clone();
    bad_vp.v_p += Ext5::ONE;
    assert!(verify_ring_switch(&params, &comm, &bad_vp, &proof, &mut Transcript::new(b"rs")).is_err());

    let mut bad_bridge = proof.clone();
    bad_bridge.bridge_u0 += Ext5::ONE;
    assert!(verify_ring_switch(&params, &comm, &claim, &bad_bridge, &mut Transcript::new(b"rs")).is_err());
}

#[test]
fn tooth_non_boolean_witness_b_eq_2_rejected() {
    let (params, mut bits, mut claim) = sample_instance(6, 404);
    let mut rng = XofRng::from_seed([44; 32]);
    assert!(matches!(
        commit_bits(&params, &{ let mut b = bits.clone(); b[0] = 2; b }, &mut rng),
        Err(RingSwitchError::NonBooleanWitness { index: 0, value: 2 })
    ));
    // Even if a malicious prover bypasses client-side input validation and commits `b[0] = 2` directly:
    bits[0] = 2;
    let raw_fp: Vec<Fp> = bits.iter().map(|&b| Fp::new(b as u64)).collect();
    claim.v_p = poly::mle_eval_base(&raw_fp, &claim.r_p);
    let (comm, st) = commit_raw_unchecked(&params, bits, &raw_fp, &mut rng);
    let forged =
        prove_ring_switch(&params, &comm, st, &claim, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();
    assert!(verify_ring_switch(&params, &comm, &claim, &forged, &mut Transcript::new(b"rs")).is_err());
}

#[test]
fn tooth_unbounded_quotient_inv2_parity_flip_rejected() {
    let (params, bits, mut claim) = sample_instance(6, 505);
    let inv2 = Fp::new(P.div_ceil(2));
    assert_eq!(inv2, Fp::TWO.inverse());

    // Forge bit 0 of v_bin (`0 <-> 1`) while keeping the linear parity equation mod p61 satisfied
    // via `q'_0_forged = (S'_0 - v'_{bin,0}) * inv(2) mod p61`!
    claim.v_bin ^= BinExt::ONE;
    let (n1, n2, stride) = (1usize << params.l1, 1usize << params.l2, 512usize);
    let alphas = dsig_binfield::poly::eq_table(&claim.r_bin[..params.l1]);
    let betas = dsig_binfield::poly::eq_table(&claim.r_bin[params.l1..]);
    let rows0 = stride * n2;
    let mut h_col = vec![Fp::ZERO; rows0];
    let mut d_cols = vec![vec![Fp::ZERO; rows0]; params.k1];
    let mut s2_0 = 0u64;
    for v in 0..n2 {
        for t in 0..320 {
            let s1: u64 = (0..n1)
                .filter(|&u| bits[(v << params.l1) + u] != 0)
                .map(|u| alphas[u].bit(t))
                .sum();
            let idx = t + stride * v;
            h_col[idx] = Fp::new(s1 & 1);
            let mut q = s1 >> 1;
            for col in &mut d_cols {
                col[idx] = Fp::new(q & 7);
                q >>= 3;
            }
            if (s1 & 1) == 1 {
                s2_0 += (BinExt::basis(t) * betas[v]).bit(0);
            }
        }
    }
    let mut dp_col = vec![Fp::ZERO; rows0];
    // For s = 1..319, use honest bounded quotients; for s = 0, inject unbounded `inv(2)` forgery!
    for s in 1..320 {
        let s2_s: u64 = (0..n2)
            .flat_map(|v| (0..320).map(move |t| (v, t)))
            .filter(|&(v, t)| h_col[t + stride * v] == Fp::ONE)
            .map(|(v, t)| (BinExt::basis(t) * betas[v]).bit(s))
            .sum();
        let mut qp = s2_s >> 1;
        for v in 0..params.k2 {
            dp_col[s + stride * v] = Fp::new(qp & 7);
            qp >>= 3;
        }
    }
    let forged_bit0 = Fp::new(claim.v_bin.bit(0));
    let q0_forged = (Fp::new(s2_0) - forged_bit0) * inv2;
    // Algebraic tooth witness: mod p61, the linear parity relation holds identically!
    assert_eq!(Fp::new(s2_0), forged_bit0 + Fp::TWO * q0_forged);
    dp_col[0] = q0_forged;

    let mut rng = XofRng::from_seed([55; 32]);
    let (comm, st) = commit_bits(&params, &bits, &mut rng).unwrap();
    let forged_proof = prove_with_aux_columns(
        &params,
        &comm,
        st,
        &claim,
        h_col,
        d_cols,
        dp_col,
        &mut rng,
        &mut Transcript::new(b"rs"),
    )
    .unwrap();
    assert_eq!(
        verify_ring_switch(&params, &comm, &claim, &forged_proof, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::SumcheckStage2)
    );
}

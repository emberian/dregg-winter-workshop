//! Unit and adversarial planted-cheater soundness tests for `dsig-ring-switch`.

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
    RingSwitchClaim, RingSwitchError, RingSwitchParams, WitnessCommitment, commit_bits,
    prove_ring_switch, verify_ring_switch, verify_ring_switch_piop,
};
use dsig_whir::WhirParams;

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
fn parameter_bounds_enforce_half_prime_margin_and_reject_tampering() {
    let half_p = (P as u128) / 2;
    let mut feasible_count = 0usize;
    for log_n in 4..=28 {
        for p in [RingSwitchParams::new(log_n), RingSwitchParams::symmetric_half(log_n)]
            .into_iter()
            .flatten()
        {
            assert!((1u128 << p.l1) < half_p, "2^l1 must be < p61/2 at log_n={log_n}");
            assert!((1u128 << (p.l2 + 8)) < half_p, "2^(l2+8) must be < p61/2 at log_n={log_n}");
            assert_eq!(p.validate(), Ok(()));
            feasible_count += 1;
        }
    }
    for log_n in 4..=20 {
        assert!(RingSwitchParams::new(log_n).is_ok(), "new({log_n})");
        assert!(RingSwitchParams::symmetric_half(log_n).is_ok(), "symmetric_half({log_n})");
    }
    assert!(feasible_count >= 30);

    let (params, bits, claim) = sample_instance(6, 77);
    let mut rng = XofRng::from_seed([7; 32]);
    let (comm, st) = commit_bits(&params, &bits, &mut rng).unwrap();
    let proof =
        prove_ring_switch(&params, &comm, st, &claim, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();

    // Tampered radix / split / non-ZK parameters must be rejected immediately by verifier.
    let mut bad_tr1 = params.clone();
    bad_tr1.top_radix1 = 16;
    assert_eq!(
        verify_ring_switch_piop(&bad_tr1, &comm, &claim, &proof, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::InvalidParams)
    );

    let mut bad_split = params.clone();
    bad_split.l1 += 1;
    assert_eq!(
        verify_ring_switch(&bad_split, &comm, &claim, &proof, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::InvalidParams)
    );

    let mut bad_zk = params.clone();
    bad_zk.b_whir = WhirParams::new(params.b_whir.num_vars(), false).unwrap();
    assert_eq!(
        verify_ring_switch(&bad_zk, &comm, &claim, &proof, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::InvalidParams)
    );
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
fn regression_mutated_binext_claims_and_bridge_rejected() {
    let (params, bits, claim) = sample_instance(8, 303);
    let mut rng = XofRng::from_seed([33; 32]);
    let (comm, st) = commit_bits(&params, &bits, &mut rng).unwrap();
    let proof =
        prove_ring_switch(&params, &comm, st, &claim, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();

    // Mutate single bits across all 5 GF(2^64) limbs of `v_bin`.
    for bit_idx in [0, 63, 128, 255, 319] {
        let mut bad_bin = claim.clone();
        bad_bin.v_bin ^= BinExt::basis(bit_idx);
        assert!(verify_ring_switch(&params, &comm, &bad_bin, &proof, &mut Transcript::new(b"rs")).is_err());
    }

    // Lying prover re-proving a mutated `v_bin` claim must fail Stage 2 sumcheck.
    let mut bad_bin = claim.clone();
    bad_bin.v_bin ^= BinExt::basis(319);
    let (comm_b, st_b) = commit_bits(&params, &bits, &mut rng).unwrap();
    let lying_proof =
        prove_ring_switch(&params, &comm_b, st_b, &bad_bin, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();
    assert_eq!(
        verify_ring_switch(&params, &comm_b, &bad_bin, &lying_proof, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::SumcheckStage2)
    );

    // Mutating `r_bin` evaluation point must also reject.
    let mut bad_rbin = claim.clone();
    bad_rbin.r_bin[0] ^= BinExt::ONE;
    assert!(verify_ring_switch(&params, &comm, &bad_rbin, &proof, &mut Transcript::new(b"rs")).is_err());

    let mut bad_vp = claim.clone();
    bad_vp.v_p += Ext5::ONE;
    assert!(verify_ring_switch(&params, &comm, &bad_vp, &proof, &mut Transcript::new(b"rs")).is_err());

    let mut bad_bridge = proof.clone();
    bad_bridge.bridge_u0 += Ext5::ONE;
    assert!(verify_ring_switch(&params, &comm, &claim, &bad_bridge, &mut Transcript::new(b"rs")).is_err());
}

#[test]
fn regression_planted_bit_flip_witness_and_non_boolean_rejected() {
    let (params, bits, claim) = sample_instance(6, 404);
    let mut rng = XofRng::from_seed([44; 32]);

    // 1. Committed witness has bit 13 flipped (`bits'[13] = bits[13] ^ 1`), prover claims original `(v_p, v_bin)`.
    let mut flipped_bits = bits.clone();
    flipped_bits[13] ^= 1;
    let (comm_flip, st_flip) = commit_bits(&params, &flipped_bits, &mut rng).unwrap();
    let bad_proof =
        prove_ring_switch(&params, &comm_flip, st_flip, &claim, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();
    assert!(verify_ring_switch(&params, &comm_flip, &claim, &bad_proof, &mut Transcript::new(b"rs")).is_err());

    // 2. Split-brain cheater: commits `flipped_bits` with `v_p` matching `flipped_bits`, but claims `v_bin`
    // of the unflipped `bits`!
    let fp_flip: Vec<Fp> = flipped_bits.iter().map(|&b| Fp::new(b as u64)).collect();
    let split_claim = RingSwitchClaim {
        r_p: claim.r_p.clone(),
        v_p: poly::mle_eval_base(&fp_flip, &claim.r_p),
        r_bin: claim.r_bin.clone(),
        v_bin: claim.v_bin, // from unflipped `bits`!
    };
    if split_claim.v_bin != eval_bin_bits(&flipped_bits, &claim.r_bin) {
        let (comm_sp, st_sp) = commit_bits(&params, &flipped_bits, &mut rng).unwrap();
        let sp_proof = prove_ring_switch(
            &params,
            &comm_sp,
            st_sp,
            &split_claim,
            &mut rng,
            &mut Transcript::new(b"rs"),
        )
        .unwrap();
        assert_eq!(
            verify_ring_switch(&params, &comm_sp, &split_claim, &sp_proof, &mut Transcript::new(b"rs")),
            Err(RingSwitchError::SumcheckStage2)
        );
    }

    // 3. Non-boolean `b[0] = 2` rejected at `commit_bits` AND inside Stage 1 boolean check even if bypassed.
    assert!(matches!(
        commit_bits(&params, &{ let mut b = bits.clone(); b[0] = 2; b }, &mut rng),
        Err(RingSwitchError::NonBooleanWitness { index: 0, value: 2 })
    ));
    let mut non_bool = bits;
    non_bool[0] = 2;
    let raw_fp: Vec<Fp> = non_bool.iter().map(|&b| Fp::new(b as u64)).collect();
    let mut nb_claim = claim;
    nb_claim.v_p = poly::mle_eval_base(&raw_fp, &nb_claim.r_p);
    let (comm_nb, st_nb) = commit_raw_unchecked(&params, non_bool, &raw_fp, &mut rng);
    let forged_nb =
        prove_ring_switch(&params, &comm_nb, st_nb, &nb_claim, &mut rng, &mut Transcript::new(b"rs"))
            .unwrap();
    assert!(verify_ring_switch(&params, &comm_nb, &nb_claim, &forged_nb, &mut Transcript::new(b"rs")).is_err());
}

#[test]
fn regression_unbounded_quotient_inv2_parity_flip_stage1_and_stage2_rejected() {
    let (params, bits, mut claim) = sample_instance(6, 505);
    let inv2 = Fp::new(P.div_ceil(2));
    assert_eq!(inv2, Fp::TWO.inverse());

    // Forge bit 0 of `v_bin` (`0 <-> 1`) via `2^{-1} mod p61` quotient forgery in BOTH Stage 2 and Stage 1!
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

    // Case A: Stage-2 `q'_0 = (S_2(0) - forged_bit0) * 2^{-1} mod p61`.
    let forged_bit0 = Fp::new(claim.v_bin.bit(0));
    let q0_forged = (Fp::new(s2_0) - forged_bit0) * inv2;
    assert_eq!(Fp::new(s2_0), forged_bit0 + Fp::TWO * q0_forged);
    let mut dp_stage2 = dp_col.clone();
    dp_stage2[0] = q0_forged;

    let mut rng = XofRng::from_seed([55; 32]);
    let (comm, st) = commit_bits(&params, &bits, &mut rng).unwrap();
    let forged_s2 = prove_with_aux_columns(
        &params,
        &comm,
        st,
        &claim,
        h_col.clone(),
        d_cols.clone(),
        dp_stage2,
        &mut rng,
        &mut Transcript::new(b"rs"),
    )
    .unwrap();
    assert_eq!(
        verify_ring_switch(&params, &comm, &claim, &forged_s2, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::SumcheckStage2)
    );

    // Case B: Stage-1 `q_{0, 0} = (S_1(0, 0) - forged_h_{0, 0}) * 2^{-1} mod p61`!
    let s1_00: u64 = (0..n1).filter(|&u| bits[u] != 0).map(|u| alphas[u].bit(0)).sum();
    let forged_h00 = Fp::ONE - h_col[0];
    let q1_forged = (Fp::new(s1_00) - forged_h00) * inv2;
    assert_eq!(Fp::new(s1_00), forged_h00 + Fp::TWO * q1_forged);
    let mut h_stage1 = h_col;
    let mut d_stage1 = d_cols;
    h_stage1[0] = forged_h00;
    d_stage1[0][0] = q1_forged;
    for col in d_stage1.iter_mut().skip(1) {
        col[0] = Fp::ZERO;
    }
    // Recompute honest Stage-2 `dp` from `h_stage1` so ONLY Stage-1's quotient range bound catches it!
    let mut forged_vbin = BinExt::ZERO;
    let mut dp_from_forged_h = vec![Fp::ZERO; rows0];
    for s in 0..320 {
        let s2_s: u64 = (0..n2)
            .flat_map(|v| (0..320).map(move |t| (v, t)))
            .filter(|&(v, t)| h_stage1[t + stride * v] == Fp::ONE)
            .map(|(v, t)| (BinExt::basis(t) * betas[v]).bit(s))
            .sum();
        if (s2_s & 1) == 1 {
            forged_vbin ^= BinExt::basis(s);
        }
        let mut qp = s2_s >> 1;
        for v in 0..params.k2 {
            dp_from_forged_h[s + stride * v] = Fp::new(qp & 7);
            qp >>= 3;
        }
    }
    let mut s1_claim = claim;
    s1_claim.v_bin = forged_vbin;
    let (comm1, st1) = commit_bits(&params, &bits, &mut rng).unwrap();
    let forged_s1 = prove_with_aux_columns(
        &params,
        &comm1,
        st1,
        &s1_claim,
        h_stage1,
        d_stage1,
        dp_from_forged_h,
        &mut rng,
        &mut Transcript::new(b"rs"),
    )
    .unwrap();
    assert_eq!(
        verify_ring_switch(&params, &comm1, &s1_claim, &forged_s1, &mut Transcript::new(b"rs")),
        Err(RingSwitchError::SumcheckStage2)
    );
}

#[test]
fn regression_replayed_transcript_and_cross_commitment_splicing_rejected() {
    let (params, bits, claim) = sample_instance(6, 606);
    let mut rng = XofRng::from_seed([66; 32]);
    let (comm1, st1) = commit_bits(&params, &bits, &mut rng).unwrap();
    let proof1 =
        prove_ring_switch(&params, &comm1, st1, &claim, &mut rng, &mut Transcript::new(b"rs-ctx-1"))
            .unwrap();

    // 1. Replay under a different transcript domain / pre-absorbed session prefix must fail.
    assert!(verify_ring_switch(&params, &comm1, &claim, &proof1, &mut Transcript::new(b"rs-ctx-2")).is_err());
    let mut dirty_t = Transcript::new(b"rs-ctx-1");
    dirty_t.absorb(b"session", b"replay-nonce");
    assert!(verify_ring_switch(&params, &comm1, &claim, &proof1, &mut dirty_t).is_err());

    // 2. Law L0: replaying `proof1` against a fresh commitment `comm2` to the EXACT SAME `bits` and `claim`
    // must fail ALREADY at the PIOP layer (`verify_ring_switch_piop`), before WHIR opening even runs!
    let (comm2, st2) = commit_bits(&params, &bits, &mut rng).unwrap();
    assert!(
        verify_ring_switch_piop(&params, &comm2, &claim, &proof1, &mut Transcript::new(b"rs-ctx-1")).is_err()
    );

    // 3. Splicing `aux_commit` or `stage1_sc` across two valid proofs of the same statement must fail.
    let proof2 =
        prove_ring_switch(&params, &comm2, st2, &claim, &mut rng, &mut Transcript::new(b"rs-ctx-1"))
            .unwrap();
    let mut spliced = proof1.clone();
    spliced.aux_commit = proof2.aux_commit;
    assert!(verify_ring_switch(&params, &comm1, &claim, &spliced, &mut Transcript::new(b"rs-ctx-1")).is_err());

    // 4. Stripping HVZK nonce from caller commitment is rejected immediately at PIOP layer.
    let mut stripped = comm1.0;
    stripped.tree_nonce = None;
    assert_eq!(
        verify_ring_switch_piop(
            &params,
            &WitnessCommitment(stripped),
            &claim,
            &proof1,
            &mut Transcript::new(b"rs-ctx-1")
        ),
        Err(RingSwitchError::Shape)
    );
}

fn instance_for(params: RingSwitchParams, seed: u64) -> (RingSwitchParams, Vec<u8>, RingSwitchClaim) {
    let log_n = params.log_n;
    let mut rng = SplitMix64::new(seed);
    let bits: Vec<u8> = (0..1usize << log_n).map(|_| (rng.next_u64() & 1) as u8).collect();
    let fp_bits: Vec<Fp> = bits.iter().map(|&b| Fp::new(b as u64)).collect();
    let r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
    let v_p = poly::mle_eval_base(&fp_bits, &r_p);
    let r_bin: Vec<BinExt> = (0..log_n).map(|_| rand_binext(&mut rng)).collect();
    let v_bin = eval_bin_bits(&bits, &r_bin);
    (params, bits, RingSwitchClaim { r_p, v_p, r_bin, v_bin })
}

fn prove_and_verify(params: RingSwitchParams, seed: u64) -> Result<(), RingSwitchError> {
    let (params, bits, claim) = instance_for(params, seed);
    let mut rng = XofRng::from_seed([seed as u8; 32]);
    let (comm, st) = commit_bits(&params, &bits, &mut rng)?;
    let proof = prove_ring_switch(&params, &comm, st, &claim, &mut rng, &mut Transcript::new(b"rs"))?;
    verify_ring_switch(&params, &comm, &claim, &proof, &mut Transcript::new(b"rs"))
}

/// The packed `Libra` bank has `4 + ceil(log2(log_n + l2 + 11)) + 3` variables and must fit in one
/// `9 + l2 + 1`-variable aux column; `(log_n, l1) = (20, 18)` (`l2 = 2`, `64` slots) needs 13 > 12
/// and used to pass `with_split` and then panic inside the prover.
#[test]
fn with_split_rejects_libra_bank_overflow() {
    use dsig_whir::Regime;
    assert_eq!(
        RingSwitchParams::with_split(20, 18, Regime::JohnsonLinear),
        Err(RingSwitchError::InvalidParams)
    );
    let fits = |log_n: usize, l2: usize| {
        let slot_vars = (log_n + l2 + 11).next_power_of_two().trailing_zeros() as usize;
        4 + slot_vars + 3 <= 9 + l2 + 1
    };
    for log_n in 4..=28usize {
        for l1 in 1..log_n {
            let l2 = log_n - l1;
            let got = RingSwitchParams::with_split(log_n, l1, Regime::JohnsonLinear);
            if l2 >= 2 && !fits(log_n, l2) {
                assert_eq!(got, Err(RingSwitchError::InvalidParams), "(log_n, l1) = ({log_n}, {l1})");
            }
            if l2 == 2 {
                assert_eq!(got.is_ok(), log_n <= 19, "(log_n, l1) = ({log_n}, {l1})");
            }
        }
    }
}

/// Every split `with_split` accepts for `log_n <= 11`, plus the tightest accepted `l2 = 2` split
/// (`log_n = 19`, where the `Libra` bank fills the aux column exactly), proves and verifies.
#[test]
fn every_accepted_split_proves_and_verifies() {
    use dsig_whir::Regime;
    let mut accepted = 0usize;
    for log_n in 4..=11usize {
        for l1 in 1..log_n {
            if let Ok(params) = RingSwitchParams::with_split(log_n, l1, Regime::JohnsonLinear) {
                assert_eq!(prove_and_verify(params, (log_n * 31 + l1) as u64), Ok(()), "({log_n}, {l1})");
                accepted += 1;
            }
        }
    }
    assert!(accepted >= 40, "accepted {accepted}");
    let tight = RingSwitchParams::with_split(19, 17, Regime::JohnsonLinear).unwrap();
    assert_eq!(prove_and_verify(tight, 1917), Ok(()));
}

/// `eval_p2_mle` (`O(k2 * l2)` via `eq_at_index`) equals the previous `eq_table(pt_v)` evaluation
/// and the MLE of the materialized `P_2` table, for every `l2` the parameters admit up to 10.
#[test]
fn eval_p2_mle_matches_table_evaluation() {
    let mut rng = SplitMix64::new(4242);
    let lambda: Vec<Ext5> = (0..320).map(|_| rng.ext5()).collect();
    for l2 in 2..=10usize {
        let k2 = (l2 + 8).div_ceil(3);
        let pt_t: Vec<Ext5> = (0..9).map(|_| rng.ext5()).collect();
        let pt_v: Vec<Ext5> = (0..l2).map(|_| rng.ext5()).collect();
        let eq_t = poly::eq_table(&pt_t);
        let eq_v = poly::eq_table(&pt_v);
        let st: Ext5 = (0..320).map(|t| eq_t[t] * lambda[t]).sum();
        let sv: Ext5 = (0..k2).map(|v| eq_v[v] * (Fp::TWO * Fp::new(8).pow(v as u64))).sum();
        let table_value = st * sv;
        assert_eq!(eval_p2_mle(&lambda, k2, &pt_t, &pt_v), table_value, "l2 = {l2}");

        let mut p2_tab = vec![Ext5::ZERO; 512 << l2];
        for v in 0..k2 {
            let scale = Fp::TWO * Fp::new(8).pow(v as u64);
            for t in 0..320 {
                p2_tab[t + 512 * v] = lambda[t] * scale;
            }
        }
        let mut pt_all = pt_t.clone();
        pt_all.extend_from_slice(&pt_v);
        assert_eq!(poly::mle_eval(&p2_tab, &pt_all), table_value, "l2 = {l2}");
    }
}

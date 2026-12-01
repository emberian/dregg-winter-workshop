//! End-to-end completeness, SIMD-vs-NTT commitment equivalence, pay-per-nonzero equivalence,
//! blinded bridge mask opening, parameter/kind binding, and adversarial mutation tests for the
//! 2-tier `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail PCS.

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;

use crate::commit::{
    commit_bits_packed, commit_bits_packed_with_mask, commit_fp, commit_fp_ntt, commit_raw_limbs,
    commit_sparse_ones,
};
use crate::fold_rel::BridgeMaskClaim;
use crate::outer_lab::{TCommitMsg, pack_l2_witness, unpack_l2_witness};
use crate::params::{AkitaParams, BRIDGE_MASK_MAX, ColumnKind};
use crate::prover::{prove_open, prove_open_linear, prove_open_linear_with_mask};
use crate::ring71::{DEG71, Ring71Coeff, fp_from_signed};
use crate::tail::{TailError, ceil_sqrt};
use crate::verifier::{
    AkitaVerifyError, verify_open, verify_open_linear, verify_open_linear_with_mask,
};

fn random_point(rng: &mut SplitMix64, n: usize) -> Vec<Ext5> {
    (0..n).map(|_| rng.ext5()).collect()
}

#[test]
fn sparse_one_hot_matches_packed_bits_and_opens() {
    let params = AkitaParams::setup(14, [7u8; 32]).unwrap();
    let ones = [3usize, 1024, 8191, 15_999];
    let mut packed = vec![0u64; params.shape.num_rings()];
    for &idx in &ones {
        packed[idx >> 6] |= 1u64 << (idx & 63);
    }
    let blinder = [11u8; 32];
    let st_sparse = commit_sparse_ones(&params, &ones, blinder);
    let st_packed = commit_bits_packed(&params, &packed, blinder);
    assert_eq!(st_sparse.tier1_muls, 0);
    assert_eq!(st_sparse.tier1_adds, ones.len());
    assert_eq!(st_packed.tier1_adds, ones.len());
    assert_eq!(st_sparse.root, st_packed.root);

    let mut rng = SplitMix64::new(99);
    let point = random_point(&mut rng, 14);
    let (v_claim, proof) = prove_open(&params, &st_sparse, &point, &mut Transcript::new(b"akita-test"));
    assert_eq!(proof.weight, Some(ones.len() as u128));
    verify_open(&params, &st_sparse.root, &point, v_claim, ColumnKind::Bit, Some(4), &proof, &mut Transcript::new(b"akita-test"))
        .unwrap();
    assert_eq!(
        verify_open(&params, &st_sparse.root, &point, v_claim, ColumnKind::Bit, Some(3), &proof, &mut Transcript::new(b"akita-test")),
        Err(AkitaVerifyError::WeightBoundExceeded)
    );
}

#[test]
fn general_fp61_simd_commit_matches_ntt_bit_for_bit_and_opens() {
    let params = AkitaParams::setup(13, [21u8; 32]).unwrap();
    let mut rng = SplitMix64::new(1234);
    let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
    let st_simd = commit_fp(&params, &evals, [33u8; 32]);
    let st_ntt = commit_fp_ntt(&params, &evals, [33u8; 32]);
    assert_eq!(st_simd.leaf_limbs, st_ntt.leaf_limbs);
    assert_eq!(st_simd.tier1, st_ntt.tier1);
    assert_eq!(st_simd.root, st_ntt.root);

    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st_simd, &point, &mut Transcript::new(b"akita-fp"));
    verify_open(&params, &st_simd.root, &point, v_claim, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"akita-fp"))
        .unwrap();
    assert_eq!(
        verify_open(&params, &st_simd.root, &point, v_claim + Ext5::ONE, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"akita-fp")),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );
    assert_eq!(
        verify_open(&params, &st_simd.root, &point, v_claim, ColumnKind::GeneralFp, Some(1), &proof, &mut Transcript::new(b"akita-fp")),
        Err(AkitaVerifyError::WeightClaimUnsupported)
    );
}

#[test]
fn tooth_expected_kind_and_parameters_are_bound() {
    let params = AkitaParams::setup(13, [55u8; 32]).unwrap();
    let mut rng = SplitMix64::new(2026);
    let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &packed, [66u8; 32]);
    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"bind"));
    verify_open(&params, &st.root, &point, v_claim, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"bind")).unwrap();

    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"bind")),
        Err(AkitaVerifyError::KindMismatch)
    );
    let mut relabelled = proof.clone();
    relabelled.kind = ColumnKind::Ternary;
    relabelled.sumcheck_p4 = vec![Ext5::ZERO; 13];
    assert!(
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::Ternary, None, &relabelled, &mut Transcript::new(b"bind"))
            .is_err()
    );
    let mut other = AkitaParams::setup(13, [55u8; 32]).unwrap();
    other.crs_seed[0] ^= 1;
    assert!(
        verify_open(&other, &st.root, &point, v_claim, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"bind")).is_err()
    );
}

#[test]
fn adversarial_mutations_all_rejected() {
    let params = AkitaParams::setup(13, [55u8; 32]).unwrap();
    let mut rng = SplitMix64::new(2027);
    let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &packed, [66u8; 32]);
    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"adv"));
    let run = |pf: &crate::prover::AkitaProof, v: Ext5| {
        verify_open(&params, &st.root, &point, v, ColumnKind::Bit, None, pf, &mut Transcript::new(b"adv"))
    };
    run(&proof, v_claim).unwrap();

    assert_eq!(run(&proof, v_claim + Ext5::ONE), Err(AkitaVerifyError::SumcheckFinalMismatch));

    let mut bad_weight = proof.clone();
    bad_weight.weight = Some(proof.weight.unwrap() - 1);
    assert_eq!(run(&bad_weight, v_claim), Err(AkitaVerifyError::SumcheckFinalMismatch));

    let mut bad_final = proof.clone();
    bad_final.sumcheck_final += Ext5::ONE;
    assert_eq!(run(&bad_final, v_claim), Err(AkitaVerifyError::SumcheckFinalMismatch));

    let mut bad_row = proof.clone();
    bad_row.row_evals[0] += Ext5::ONE;
    assert_eq!(run(&bad_row, v_claim), Err(AkitaVerifyError::RowEvalMismatch));

    let mut bad_uv = proof.clone();
    bad_uv.u_v[0] = bad_uv.u_v[0].add(&Ring71Coeff::one());
    assert!(matches!(run(&bad_uv, v_claim), Err(AkitaVerifyError::Tail(_))));

    let mut bad_t = proof.clone();
    match &mut bad_t.outer_lab.rounds[0].t_msg {
        TCommitMsg::Outer(c) => c[0] = c[0].add(&Ring71Coeff::one()),
        TCommitMsg::Direct(cs) => cs[0][0] = cs[0][0].add(&Ring71Coeff::one()),
    }
    assert!(matches!(run(&bad_t, v_claim), Err(AkitaVerifyError::Tail(_))));

    // Final witness over l_2 bound: rejected cleanly with FinalL2Bound.
    let (plan, _) = params.lab_for(ColumnKind::Bit);
    let last = plan.rounds.last().unwrap();
    let mut z = unpack_l2_witness(&proof.outer_lab.final_witness, last.bw * DEG71).unwrap();
    z[0] = ceil_sqrt(last.out_bound_sq) as i64 + 1;
    let mut bad_norm = proof.clone();
    bad_norm.outer_lab.final_witness = pack_l2_witness(&z).unwrap();
    assert_eq!(run(&bad_norm, v_claim), Err(AkitaVerifyError::Tail(TailError::FinalL2Bound)));

    // Truncated final witness: rejected as Shape.
    let mut short = proof.clone();
    short.outer_lab.final_witness.pop();
    assert_eq!(run(&short, v_claim), Err(AkitaVerifyError::Tail(TailError::Shape)));

    // Non-boolean `{0, 1, -1}` witness: weight 1, yet `(-1)(1 - (-1)) != 0` violates `b(1 - b) = 0`.
    let (m_rows, n_col) = (params.shape.m_rows, params.shape.n_col);
    let mut nonbool_limbs: Vec<Vec<Ring71Coeff>> = (0..m_rows).map(|_| vec![Ring71Coeff::ZERO; n_col]).collect();
    nonbool_limbs[0][0].0[0] = fp_from_signed(-1);
    let mut nonbool_evals = vec![Fp::ZERO; params.shape.num_scalars()];
    nonbool_evals[0] = fp_from_signed(-1);
    let st_nb = commit_raw_limbs(&params, ColumnKind::Bit, nonbool_evals, nonbool_limbs, [77u8; 32]);
    let (v_nb, proof_nb) = prove_open(&params, &st_nb, &point, &mut Transcript::new(b"adv-nb"));
    assert_eq!(proof_nb.weight, Some(1));
    assert_eq!(
        verify_open(&params, &st_nb.root, &point, v_nb, ColumnKind::Bit, None, &proof_nb, &mut Transcript::new(b"adv-nb")),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );
}

fn two_point_weights(p0: &[Ext5], p1: &[Ext5], c: Ext5) -> Vec<Ext5> {
    let (e0, e1) = (dsig_field::poly::eq_table(p0), dsig_field::poly::eq_table(p1));
    e0.iter().zip(&e1).map(|(&a, &b)| a + c * b).collect()
}

#[test]
fn linear_form_opening_and_blinded_mask_claim_and_teeth() {
    let nv = 13;
    let params = AkitaParams::setup_norm1(nv, [5u8; 32]).unwrap();
    let mut rng = SplitMix64::new(808);
    let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &words, [6u8; 32]);
    let (p0, p1, c) = (random_point(&mut rng, nv), random_point(&mut rng, nv), rng.ext5());
    let weights = two_point_weights(&p0, &p1, c);
    let w_at = |z: &[Ext5]| dsig_field::poly::eq_eval(&p0, z) + c * dsig_field::poly::eq_eval(&p1, z);

    let (v, proof) = prove_open_linear(&params, &st, weights.clone(), &mut Transcript::new(b"akita-lin"));
    let direct = dsig_field::poly::mle_eval_base(&st.evals, &p0) + c * dsig_field::poly::mle_eval_base(&st.evals, &p1);
    assert_eq!(v, direct);
    verify_open_linear(&params, &st.root, &w_at, v, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"akita-lin"))
        .unwrap();
    assert_eq!(
        verify_open_linear(&params, &st.root, &w_at, v + Ext5::ONE, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"akita-lin")),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );

    // Blinded bridge mask committed inside root + checked in round 0 merged traces!
    let mask_counts = 640usize;
    let mparams = AkitaParams::setup_norm1_with_mask(nv, mask_counts, [9u8; 32]).unwrap();
    let masks: Vec<i64> = (0..mask_counts)
        .map(|_| (rng.next_u64() % (2 * BRIDGE_MASK_MAX as u64 + 1)) as i64 - BRIDGE_MASK_MAX)
        .collect();
    let mst = commit_bits_packed_with_mask(&mparams, &words, masks.clone(), [10u8; 32]);
    let eta = rng.ext5();
    let eta_powers: Vec<Ext5> = core::iter::successors(Some(Ext5::ONE), |p| Some(*p * eta))
        .take(mask_counts)
        .collect();
    let mask_eval: Ext5 = masks
        .iter()
        .zip(&eta_powers)
        .map(|(&m, &ep)| ep.mul_base(fp_from_signed(m)))
        .sum();
    let mc = BridgeMaskClaim { eta_powers: &eta_powers, mask_eval };
    let (mv, mproof) = prove_open_linear_with_mask(&mparams, &mst, weights, Some(mc), &mut Transcript::new(b"akita-mask"));
    verify_open_linear_with_mask(&mparams, &mst.root, &w_at, mv, ColumnKind::Bit, None, Some(mc), &mproof, &mut Transcript::new(b"akita-mask"))
        .unwrap();

    // Tooth: forging `mask_eval` by +1 fails the merged round-0 JL trace check!
    let bad_mc = BridgeMaskClaim { eta_powers: &eta_powers, mask_eval: mask_eval + Ext5::ONE };
    assert_eq!(
        verify_open_linear_with_mask(&mparams, &mst.root, &w_at, mv, ColumnKind::Bit, None, Some(bad_mc), &mproof, &mut Transcript::new(b"akita-mask")),
        Err(AkitaVerifyError::Tail(TailError::JlTraceMismatch))
    );
}

#[test]
fn proof_size_report() {
    for nv in [13usize, 16] {
        let params = AkitaParams::setup_norm1(nv, [3u8; 32]).unwrap();
        let mut rng = SplitMix64::new(nv as u64);
        let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
        let st = commit_bits_packed(&params, &packed, [4u8; 32]);
        let point = random_point(&mut rng, nv);
        let (v, pf) = prove_open(&params, &st, &point, &mut Transcript::new(b"size"));
        verify_open(&params, &st.root, &point, v, ColumnKind::Bit, None, &pf, &mut Transcript::new(b"size")).unwrap();
        eprintln!(
            "nv={nv} shape=({}x{}) k0={} k1={} root={} B, opening={} B ({:.2} KiB)",
            params.shape.m_rows,
            params.shape.n_col,
            params.shape.kappa_0,
            params.shape.kappa_1,
            st.root.wire_bytes(),
            pf.wire_bytes(),
            pf.wire_bytes() as f64 / 1024.0,
        );
    }
}

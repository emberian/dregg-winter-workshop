//! End-to-end completeness, pay-per-nonzero equivalence, parameter/kind binding, and adversarial
//! mutation tests for the `Akita` + `LaBRADOR` opening.

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;

use crate::commit::{commit_bits_packed, commit_fp, commit_raw_limbs, commit_sparse_ones};
use crate::labrador::LabradorError;
use crate::params::{AkitaParams, ColumnKind};
use crate::prover::prove_open;
use crate::ring64::{Ring64Coeff, Ring64Ntt, fp_from_signed};
use crate::verifier::{AkitaVerifyError, verify_open};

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
    // The exact weight claim rejects a tighter caller bound.
    assert_eq!(
        verify_open(&params, &st_sparse.root, &point, v_claim, ColumnKind::Bit, Some(3), &proof, &mut Transcript::new(b"akita-test")),
        Err(AkitaVerifyError::WeightBoundExceeded)
    );
}

#[test]
fn general_fp61_six_limb_completeness_and_wrong_value() {
    let params = AkitaParams::setup(13, [21u8; 32]).unwrap();
    let mut rng = SplitMix64::new(1234);
    let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
    let st = commit_fp(&params, &evals, [33u8; 32]);
    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"akita-fp"));
    verify_open(&params, &st.root, &point, v_claim, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"akita-fp"))
        .unwrap();
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim + Ext5::ONE, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"akita-fp")),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::GeneralFp, Some(1), &proof, &mut Transcript::new(b"akita-fp")),
        Err(AkitaVerifyError::WeightClaimUnsupported)
    );
}

/// The verifier, not the proof, decides which column kind is being opened, and the CRS seed and
/// kind are bound into the transcript.
#[test]
fn tooth_expected_kind_and_parameters_are_bound() {
    let params = AkitaParams::setup(13, [55u8; 32]).unwrap();
    let mut rng = SplitMix64::new(2026);
    let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &packed, [66u8; 32]);
    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"bind"));
    verify_open(&params, &st.root, &point, v_claim, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"bind")).unwrap();

    // A caller expecting a GeneralFp column must not accept a Bit-kind proof, and vice versa.
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"bind")),
        Err(AkitaVerifyError::KindMismatch)
    );
    // Relabelling the proof's kind does not help: the transcript binds the kind tag.
    let mut relabelled = proof.clone();
    relabelled.kind = ColumnKind::Ternary;
    relabelled.sumcheck_p4 = vec![Ext5::ZERO; 13];
    assert!(
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::Ternary, None, &relabelled, &mut Transcript::new(b"bind"))
            .is_err()
    );
    // Same matrices, different recorded seed: the descriptor changes the transcript.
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

    // Lying about the weight is caught by the sumcheck (the zerocheck makes `sum w^2` exact).
    let mut bad_weight = proof.clone();
    bad_weight.weight = Some(proof.weight.unwrap() - 1);
    assert_eq!(run(&bad_weight, v_claim), Err(AkitaVerifyError::SumcheckFinalMismatch));

    let mut bad_final = proof.clone();
    bad_final.sumcheck_final += Ext5::ONE;
    assert_eq!(run(&bad_final, v_claim), Err(AkitaVerifyError::SumcheckFinalMismatch));

    let mut bad_t0 = proof.clone();
    bad_t0.tier0_e4[0][1] += Ext5::ONE;
    assert!(run(&bad_t0, v_claim).is_err());

    let mut bad_t2 = proof.clone();
    bad_t2.t2_folded[1].0[0] = bad_t2.t2_folded[1].0[0].add(&Ring64Ntt::ONE);
    assert!(run(&bad_t2, v_claim).is_err());

    let mut bad_final_w = proof.clone();
    bad_final_w.labrador.final_witness[0][0] += 1;
    assert!(matches!(run(&bad_final_w, v_claim), Err(AkitaVerifyError::Labrador(_))));

    let mut bad_blocks = proof.clone();
    bad_blocks.labrador.initial_blocks[0].0[0] = bad_blocks.labrador.initial_blocks[0].0[0].add(&Ring64Ntt::ONE);
    assert!(matches!(run(&bad_blocks, v_claim), Err(AkitaVerifyError::Labrador(_))));

    let mut short = proof.clone();
    short.labrador.final_witness.pop();
    assert_eq!(run(&short, v_claim), Err(AkitaVerifyError::Labrador(LabradorError::Shape)));

    // Non-boolean `{0, 1, -1}` witness: weight 1, yet `(-1)(1 - (-1)) != 0` violates `b(1 - b) = 0`.
    let num_slices = params.shape.d0 * params.shape.d1;
    let d2 = params.shape.d2;
    let mut nonbool_limbs: Vec<Vec<Ring64Coeff>> = (0..num_slices).map(|_| vec![Ring64Coeff::ZERO; d2]).collect();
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
            "nv={nv} shape=({},{},{}) witness={} rings, rounds={}, wire={} B",
            params.shape.d0,
            params.shape.d1,
            params.shape.d2,
            params.shape.labrador_witness_len(ColumnKind::Bit),
            pf.labrador.rounds.len(),
            pf.wire_bytes()
        );
    }
}

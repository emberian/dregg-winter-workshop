//! End-to-end completeness, pay-per-nonzero equivalence, sub-64 KiB wire budget, and adversarial
//! mutation tests (`norm-overflow`, `wrong evaluation`, `tampered JL`, and `{0, 1, -1}` non-boolean!).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;

use crate::commit::{commit_bits_packed, commit_fp, commit_raw_limbs, commit_sparse_ones};
use crate::params::{AkitaParams, ColumnKind};
use crate::prover::prove_open;
use crate::ring64::{RING_DIM, Ring64Coeff, fp_from_signed};
use crate::verifier::{AkitaVerifyError, verify_open};

#[test]
fn sparse_one_hot_matches_packed_bits_and_opens_under_64kib() {
    let params = AkitaParams::setup(14, [7u8; 32]).unwrap(); // N = 2^14 = 16,384
    let ones = [3usize, 1024, 8191, 15_999];
    let mut packed = vec![0u64; params.shape.num_rings()];
    for &idx in &ones {
        packed[idx >> 6] |= 1u64 << (idx & 63);
    }
    let blinder = [11u8; 32];
    let st_sparse = commit_sparse_ones(&params, &ones, blinder);
    let st_packed = commit_bits_packed(&params, &packed, blinder);

    // Pay-per-nonzero invariant: 0 multiplications, exact `ones.len()` leaf additions, identical root!
    assert_eq!(st_sparse.tier1_muls, 0);
    assert_eq!(st_sparse.tier1_adds, ones.len());
    assert_eq!(st_packed.tier1_muls, 0);
    assert_eq!(st_packed.tier1_adds, ones.len());
    assert_eq!(st_sparse.root, st_packed.root);

    let mut rng = SplitMix64::new(99);
    let point: Vec<Ext5> = (0..14).map(|_| rng.ext5()).collect();
    let mut p_tr = Transcript::new(b"akita-test");
    let (v_claim, proof) = prove_open(&params, &st_sparse, &point, &mut p_tr);
    assert!(proof.wire_bytes() < 64 * 1024, "wire_bytes = {}", proof.wire_bytes());

    let mut v_tr = Transcript::new(b"akita-test");
    verify_open(&params, &st_sparse.root, &point, v_claim, 16_384, &proof, &mut v_tr).unwrap();
}

#[test]
fn general_fp61_four_limb_completeness() {
    let params = AkitaParams::setup(13, [21u8; 32]).unwrap(); // N = 2^13 = 8,192
    let mut rng = SplitMix64::new(1234);
    let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
    let st = commit_fp(&params, &evals, [33u8; 32]);
    let point: Vec<Ext5> = (0..13).map(|_| rng.ext5()).collect();

    let mut p_tr = Transcript::new(b"akita-fp");
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut p_tr);
    assert!(proof.wire_bytes() < 64 * 1024);

    let max_sq = (params.shape.num_scalars() as u128) * (1u128 << 30);
    let mut v_tr = Transcript::new(b"akita-fp");
    verify_open(&params, &st.root, &point, v_claim, max_sq, &proof, &mut v_tr).unwrap();
}

#[test]
fn adversarial_mutations_all_rejected() {
    let params = AkitaParams::setup(13, [55u8; 32]).unwrap();
    let mut rng = SplitMix64::new(2026);
    let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &packed, [66u8; 32]);
    let point: Vec<Ext5> = (0..13).map(|_| rng.ext5()).collect();

    let mut p_tr = Transcript::new(b"adv");
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut p_tr);
    let n_bound = params.shape.num_scalars() as u128;

    // 1. Wrong evaluation claim (`v_claim + 1`, plus forged `limb_eval_claims[0] + 1`).
    let mut bad_eval_proof = proof.clone();
    bad_eval_proof.limb_eval_claims[0] += Ext5::ONE;
    let mut tr1 = Transcript::new(b"adv");
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim + Ext5::ONE, n_bound, &bad_eval_proof, &mut tr1),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );

    // 2. Tampered JL projection (`jl_proj[0] ^= 1` AND overflow `jl_proj` tamper).
    let mut bad_jl = proof.clone();
    bad_jl.jl_proj[0] += 1;
    let mut tr2 = Transcript::new(b"adv");
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, n_bound, &bad_jl, &mut tr2),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );
    let mut huge_jl = proof.clone();
    huge_jl.jl_proj[0] = 1i64 << 40;
    let mut tr2b = Transcript::new(b"adv");
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, n_bound, &huge_jl, &mut tr2b),
        Err(AkitaVerifyError::JlNormExceeded)
    );

    // 3. Norm-overflow witness (`||w||_2^2 > beta^2`), honest-reported, lying-forged, and JL-zeroed!
    let tight_beta_sq = 10u128; // packed random bits have ~4,096 ones >> 10
    let mut tr3 = Transcript::new(b"adv");
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, tight_beta_sq, &proof, &mut tr3),
        Err(AkitaVerifyError::NormBoundExceeded)
    );
    let mut forged_sq = proof.clone();
    forged_sq.limb_sq_norms[0] = tight_beta_sq; // lie about ||w||_2^2 -> caught by JL norm!
    let mut tr3b = Transcript::new(b"adv");
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, tight_beta_sq, &forged_sq, &mut tr3b),
        Err(AkitaVerifyError::JlNormExceeded)
    );
    forged_sq.jl_proj = [0; crate::jl_norm::JL_ROWS]; // also zero out JL -> caught by sumcheck!
    let mut tr3c = Transcript::new(b"adv");
    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, tight_beta_sq, &forged_sq, &mut tr3c),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );

    // 4. Non-boolean `{0, 1, -1}` witness: `||w||_inf = 1` and `||w||_2^2 = 1 <= n_bound` (passes ALL
    //    norm checks!), yet MUST be rejected because `(-1) * (1 - (-1)) = -2 != 0` violates `b(1-b)=0`!
    let num_slices = params.shape.d0 * params.shape.d1;
    let d2 = params.shape.d2;
    let mut nonbool_limbs: Vec<Vec<Ring64Coeff>> =
        (0..num_slices).map(|_| vec![Ring64Coeff::ZERO; d2]).collect();
    nonbool_limbs[0][0].0[0] = fp_from_signed(-1); // -1 entry!
    let mut nonbool_evals = vec![Fp::ZERO; params.shape.num_scalars()];
    nonbool_evals[0] = fp_from_signed(-1);
    let _ = RING_DIM;
    let st_nonbool = commit_raw_limbs(&params, ColumnKind::Bit, nonbool_evals, nonbool_limbs, [77u8; 32]);

    let mut p_nb = Transcript::new(b"adv-nb");
    let (v_nb, proof_nb) = prove_open(&params, &st_nonbool, &point, &mut p_nb);
    assert_eq!(proof_nb.limb_sq_norms[0], 1); // passes l_2 norm check!
    let mut v_nb_tr = Transcript::new(b"adv-nb");
    assert_eq!(
        verify_open(&params, &st_nonbool.root, &point, v_nb, n_bound, &proof_nb, &mut v_nb_tr),
        Err(AkitaVerifyError::SumcheckFinalMismatch)
    );
}

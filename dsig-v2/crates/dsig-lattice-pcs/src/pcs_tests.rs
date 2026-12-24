//! End-to-end completeness, SIMD-vs-NTT commitment equivalence, pay-per-nonzero equivalence,
//! blinded bridge mask opening, parameter/kind binding, and adversarial mutation tests for the
//! 2-tier `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail PCS.

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::{Transcript, WordChannel};

use crate::commit::{
    OuterLab71ProverState,
    commit_bits_packed, commit_bits_packed_with_mask, commit_fp_int16, commit_fp, commit_raw_limbs,
    commit_sparse_ones,
};
use crate::fold_rel::BridgeMaskClaim;
use crate::outer_lab::{TCommitMsg, pack_l2_witness, unpack_l2_witness};
use crate::params::{OuterLab71Params, BRIDGE_MASK_MAX, ColumnKind};
use crate::prover::{LinearForm, prove_open, prove_open_linear, prove_open_linear_with_mask};
use crate::ring71::{CHAL71_MAX_TRIALS, DEG71, Ring71Coeff, SecurityTier, fp_from_signed};
use crate::jl::{TailError, ceil_sqrt};
use crate::verifier::{
    OuterLab71VerifyError, verify_open, verify_open_linear, verify_open_linear_with_mask,
};

/// The tests here take turns: `ratio_probe` is one maximum for the process, which some of them read and others raise with
/// witnesses that are malformed on purpose.
fn turn() -> std::sync::MutexGuard<'static, ()> {
    static TURN: std::sync::Mutex<()> = std::sync::Mutex::new(());
    TURN.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn random_point(rng: &mut SplitMix64, n: usize) -> Vec<Ext5> {
    (0..n).map(|_| rng.ext5()).collect()
}

#[test]
fn sparse_one_hot_matches_packed_bits_and_opens() {
    let _turn = turn();
    let params = OuterLab71Params::setup_for_tier(14, SecurityTier::Everyday80, [7u8; 32]).unwrap();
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
    let (v_claim, proof) = prove_open(&params, &st_sparse, &point, &mut Transcript::new(b"outerlab-test")).unwrap();
    assert_eq!(proof.weight, Some(ones.len() as u128));
    verify_open(&params, &st_sparse.root, &point, v_claim, ColumnKind::Bit, Some(4), &proof, &mut Transcript::new(b"outerlab-test"))
        .unwrap();
    assert_eq!(
        verify_open(&params, &st_sparse.root, &point, v_claim, ColumnKind::Bit, Some(3), &proof, &mut Transcript::new(b"outerlab-test")),
        Err(OuterLab71VerifyError::WeightBoundExceeded)
    );
}

#[test]
fn general_fp61_simd_commit_matches_ntt_bit_for_bit_and_opens() {
    let _turn = turn();
    let params = OuterLab71Params::setup_for_tier(13, SecurityTier::Everyday80, [21u8; 32]).unwrap();
    let mut rng = SplitMix64::new(1234);
    let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
    let st_simd = commit_fp_int16(&params, &evals, [33u8; 32]);
    let st_ntt = commit_fp(&params, &evals, [33u8; 32]);
    assert_eq!(st_simd.leaf_limbs, st_ntt.leaf_limbs);
    assert_eq!(st_simd.tier1, st_ntt.tier1);
    assert_eq!(st_simd.root, st_ntt.root);

    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st_simd, &point, &mut Transcript::new(b"outerlab-fp")).unwrap();
    verify_open(&params, &st_simd.root, &point, v_claim, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"outerlab-fp"))
        .unwrap();
    assert_eq!(
        verify_open(&params, &st_simd.root, &point, v_claim + Ext5::ONE, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"outerlab-fp")),
        Err(OuterLab71VerifyError::SumcheckFinalMismatch)
    );
    assert_eq!(
        verify_open(&params, &st_simd.root, &point, v_claim, ColumnKind::GeneralFp, Some(1), &proof, &mut Transcript::new(b"outerlab-fp")),
        Err(OuterLab71VerifyError::WeightClaimUnsupported)
    );
}

#[test]
fn regression_expected_kind_and_parameters_are_bound() {
    let _turn = turn();
    let params = OuterLab71Params::setup_for_tier(13, SecurityTier::Everyday80, [55u8; 32]).unwrap();
    let mut rng = SplitMix64::new(2026);
    let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &packed, [66u8; 32]);
    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"bind")).unwrap();
    verify_open(&params, &st.root, &point, v_claim, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"bind")).unwrap();

    assert_eq!(
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"bind")),
        Err(OuterLab71VerifyError::KindMismatch)
    );
    let mut relabelled = proof.clone();
    relabelled.kind = ColumnKind::Ternary;
    relabelled.fastbool_proj = None;
    relabelled.sumcheck_msgs = crate::sumcheck::OpeningSumcheckMsgs::Deg4(vec![[Ext5::ZERO; 4]; 13]);
    assert!(
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::Ternary, None, &relabelled, &mut Transcript::new(b"bind"))
            .is_err()
    );
    let mut other = OuterLab71Params::setup_for_tier(13, SecurityTier::Everyday80, [55u8; 32]).unwrap();
    other.crs_seed[0] ^= 1;
    assert!(
        verify_open(&other, &st.root, &point, v_claim, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"bind")).is_err()
    );
}

#[test]
fn adversarial_mutations_all_rejected() {
    let _turn = turn();
    let params = OuterLab71Params::setup_for_tier(13, SecurityTier::Everyday80, [55u8; 32]).unwrap();
    let mut rng = SplitMix64::new(2027);
    let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &packed, [66u8; 32]);
    let point = random_point(&mut rng, 13);
    let (v_claim, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"adv")).unwrap();
    let run = |pf: &crate::prover::OuterLab71Proof, v: Ext5| {
        verify_open(&params, &st.root, &point, v, ColumnKind::Bit, None, pf, &mut Transcript::new(b"adv"))
    };
    run(&proof, v_claim).unwrap();

    assert_eq!(run(&proof, v_claim + Ext5::ONE), Err(OuterLab71VerifyError::SumcheckFinalMismatch));

    let mut bad_weight = proof.clone();
    bad_weight.weight = Some(proof.weight.unwrap() - 1);
    assert_eq!(run(&bad_weight, v_claim), Err(OuterLab71VerifyError::SumcheckFinalMismatch));

    let mut bad_final = proof.clone();
    bad_final.sumcheck_final += Ext5::ONE;
    assert_eq!(run(&bad_final, v_claim), Err(OuterLab71VerifyError::SumcheckFinalMismatch));

    let mut bad_row = proof.clone();
    bad_row.row_evals[0] += Ext5::ONE;
    assert_eq!(run(&bad_row, v_claim), Err(OuterLab71VerifyError::RowEvalMismatch));

    let mut bad_uv = proof.clone();
    bad_uv.u_v[0] = bad_uv.u_v[0].add(&Ring71Coeff::one());
    assert!(matches!(run(&bad_uv, v_claim), Err(OuterLab71VerifyError::Tail(_))));

    let mut bad_t = proof.clone();
    match &mut bad_t.outer_lab.rounds[0].t_msg {
        TCommitMsg::Outer(c) => c[0] = c[0].add(&Ring71Coeff::one()),
        TCommitMsg::Direct(cs) => cs[0][0] = cs[0][0].add(&Ring71Coeff::one()),
    }
    assert!(matches!(run(&bad_t, v_claim), Err(OuterLab71VerifyError::Tail(_))));

    // Final witness over l_2 bound: rejected cleanly with FinalL2Bound.
    let (plan, _) = params.lab_for(ColumnKind::Bit);
    let last = plan.rounds.last().unwrap();
    let mut z = unpack_l2_witness(&proof.outer_lab.final_witness, last.bw * DEG71).unwrap();
    z[0] = ceil_sqrt(last.out_bound_sq) as i64 + 1;
    let mut bad_norm = proof.clone();
    bad_norm.outer_lab.final_witness = pack_l2_witness(&z).unwrap();
    assert_eq!(run(&bad_norm, v_claim), Err(OuterLab71VerifyError::Tail(TailError::FinalL2Bound)));

    // Truncated final witness: rejected as Shape.
    let mut short = proof.clone();
    short.outer_lab.final_witness.pop();
    assert_eq!(run(&short, v_claim), Err(OuterLab71VerifyError::Tail(TailError::Shape)));

    // Out-of-range or tampered `[HKKTW26]` challenge nonces: rejected cleanly.
    let mut oob_row_nonce = proof.clone();
    oob_row_nonce.row_fold_nonce = CHAL71_MAX_TRIALS;
    assert_eq!(run(&oob_row_nonce, v_claim), Err(OuterLab71VerifyError::Shape));
    let mut bad_row_nonce = proof.clone();
    bad_row_nonce.row_fold_nonce ^= 1;
    assert!(matches!(run(&bad_row_nonce, v_claim), Err(OuterLab71VerifyError::Tail(_))));

    let mut oob_fold_nonce = proof.clone();
    oob_fold_nonce.outer_lab.rounds[0].fold_nonce = CHAL71_MAX_TRIALS;
    assert_eq!(run(&oob_fold_nonce, v_claim), Err(OuterLab71VerifyError::Tail(TailError::Shape)));
    let mut bad_fold_nonce = proof.clone();
    bad_fold_nonce.outer_lab.rounds[0].fold_nonce ^= 1;
    assert!(matches!(run(&bad_fold_nonce, v_claim), Err(OuterLab71VerifyError::Tail(_))));

    // Non-boolean `{0, 1, -1}` witness: weight 1, yet `(-1)(-1 - 1) = +2 != 0` violates `b(b - 1) = 0`.
    let (m_rows, n_col) = (params.shape.m_rows, params.shape.n_col);
    let mut nonbool_limbs: Vec<Vec<Ring71Coeff>> = (0..m_rows).map(|_| vec![Ring71Coeff::ZERO; n_col]).collect();
    nonbool_limbs[0][0].0[0] = fp_from_signed(-1);
    let mut nonbool_evals = vec![Fp::ZERO; params.shape.num_scalars()];
    nonbool_evals[0] = fp_from_signed(-1);
    let st_nb = commit_raw_limbs(&params, ColumnKind::Bit, nonbool_evals, nonbool_limbs, [77u8; 32]);
    let (v_nb, proof_nb) = prove_open(&params, &st_nb, &point, &mut Transcript::new(b"adv-nb")).unwrap();
    assert_eq!(proof_nb.weight, Some(1));
    assert_eq!(
        verify_open(&params, &st_nb.root, &point, v_nb, ColumnKind::Bit, None, &proof_nb, &mut Transcript::new(b"adv-nb")),
        Err(OuterLab71VerifyError::SumcheckFinalMismatch)
    );

    // Non-boolean integer `w(0) = 2` witness: small norm `||w||_2^2 = 4 < Q_0`, `2(2 - 1) = 2 != 0`.
    let mut two_limbs: Vec<Vec<Ring71Coeff>> = (0..m_rows).map(|_| vec![Ring71Coeff::ZERO; n_col]).collect();
    two_limbs[0][0].0[0] = Fp::new(2);
    let mut two_evals = vec![Fp::ZERO; params.shape.num_scalars()];
    two_evals[0] = Fp::new(2);
    let st_two = commit_raw_limbs(&params, ColumnKind::Bit, two_evals, two_limbs, [78u8; 32]);
    let (v_two, proof_two) = prove_open(&params, &st_two, &point, &mut Transcript::new(b"adv-two")).unwrap();
    assert_eq!(
        verify_open(&params, &st_two.root, &point, v_two, ColumnKind::Bit, None, &proof_two, &mut Transcript::new(b"adv-two")),
        Err(OuterLab71VerifyError::SumcheckFinalMismatch)
    );

    // Tampered FastBool projection output `y[0] += 1`: rejected cleanly with SumcheckFinalMismatch.
    let mut bad_fb = proof.clone();
    bad_fb.fastbool_proj.as_mut().unwrap().y[0] = bad_fb.fastbool_proj.as_ref().unwrap().y[0].wrapping_add(1);
    assert_eq!(run(&bad_fb, v_claim), Err(OuterLab71VerifyError::SumcheckFinalMismatch));

    // Tampered FastBool projection exceeding cap_sq: rejected cleanly with FastBoolNormBound.
    let mut bad_fb_norm = proof.clone();
    bad_fb_norm.fastbool_proj.as_mut().unwrap().y[0] = i32::MAX;
    assert_eq!(run(&bad_fb_norm, v_claim), Err(OuterLab71VerifyError::FastBoolNormBound));

    // High-norm Remark 3.8 wraparound witness `[-(P-1)/2, -(P-1)/2, -(P-1)/2, (P-1)/2, 0, ...]`:
    // satisfies `sum w(w - 1) == 0 (mod P)` yet is rejected by BOTH the FastBool 5-layer ternary
    // projection (`!check_norm_bounds`) AND `OuterLab` round-0 JL (`ProveError::JlProjection`)!
    let half_p = ((dsig_field::fp::P - 1) / 2) as i64;
    let mut wrap_limbs: Vec<Vec<Ring71Coeff>> = (0..m_rows).map(|_| vec![Ring71Coeff::ZERO; n_col]).collect();
    let mut wrap_evals = vec![Fp::ZERO; params.shape.num_scalars()];
    for (idx, val) in [(0, -half_p), (1, -half_p), (2, -half_p), (3, half_p)] {
        wrap_limbs[0][0].0[idx] = fp_from_signed(val);
        wrap_evals[idx] = fp_from_signed(val);
    }
    let fb_p = crate::fastbool::FastBoolParams::for_num_vars(params.shape.num_vars).unwrap();
    let fb_wrap = crate::fastbool::forward_fp_exact(fb_p, &wrap_evals, &mut Transcript::new(b"adv-wrap-fb"));
    assert!(!fb_wrap.proof.check_norm_bounds(&fb_p));
    let st_wrap = commit_raw_limbs(&params, ColumnKind::Bit, wrap_evals, wrap_limbs, [79u8; 32]);
    assert!(matches!(
        prove_open(&params, &st_wrap, &point, &mut Transcript::new(b"adv-wrap")),
        Err(crate::jl::ProveError::JlProjection { round: 0 })
    ));
}

fn two_point_weights(p0: &[Ext5], p1: &[Ext5], c: Ext5) -> Vec<Ext5> {
    let (e0, e1) = (dsig_field::poly::eq_table(p0), dsig_field::poly::eq_table(p1));
    e0.iter().zip(&e1).map(|(&a, &b)| a + c * b).collect()
}

/// A bit column is opened from its packed words alone, and its proof is the one made with every word spread out into a
/// ring element: at a point, at a dense form and at a factored one.
#[test]
fn a_packed_bit_column_opens_as_its_expanded_one_does() {
    let _turn = turn();
    struct Split(Vec<Ext5>, Vec<Ext5>);
    /// Another form's weights, all of one slice: two terms that add up to them.
    struct Whole(Vec<Ext5>);
    impl LinearForm for Whole {
        fn num_weights(&self) -> usize {
            self.0.len()
        }
        fn absorb<T: WordChannel>(&self, tr: &mut T) {
            self.0[..].absorb(tr);
        }
        fn weights(&self) -> Vec<Ext5> {
            self.0.clone()
        }
        fn weight_at(&self, z: &[Ext5]) -> Ext5 {
            self.0[..].weight_at(z)
        }
        fn factored_weights(&self) -> Option<Vec<(Vec<Ext5>, Vec<Ext5>)>> {
            let two = Ext5::ONE + Ext5::ONE;
            Some(vec![(self.0.clone(), vec![two]), (self.0.clone(), vec![-Ext5::ONE])])
        }
    }
    impl LinearForm for Split {
        fn num_weights(&self) -> usize {
            self.0.len() * self.1.len()
        }
        fn absorb<T: WordChannel>(&self, tr: &mut T) {
            tr.absorb_field(b"test/lo", &self.0);
            tr.absorb_field(b"test/hi", &self.1);
        }
        fn weights(&self) -> Vec<Ext5> {
            self.1.iter().flat_map(|h| self.0.iter().map(move |l| *h * *l)).collect()
        }
        fn weight_at(&self, z: &[Ext5]) -> Ext5 {
            dsig_field::poly::mle_eval(&self.weights(), z)
        }
        fn factored_weights(&self) -> Option<Vec<(Vec<Ext5>, Vec<Ext5>)>> {
            Some(vec![(self.0.clone(), self.1.clone())])
        }
    }
    let nv = 14;
    let params = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Everyday80, [9u8; 32]).unwrap();
    let mut rng = SplitMix64::new(71);
    // Full words, empty ones, and ordinary ones.
    let words: Vec<u64> = (0..params.shape.num_rings()).map(|i| [0, u64::MAX, rng.next_u64(), rng.next_u64()][i % 4]).collect();
    let packed = commit_bits_packed(&params, &words, [6u8; 32]);
    assert!(packed.evals.is_empty() && packed.leaf_limbs.is_empty());
    let mut expanded = commit_bits_packed(&params, &words, [6u8; 32]);
    expanded.evals = crate::commit::bit_evals(&params, &words);
    expanded.leaf_limbs = crate::commit::bit_leaf_limbs(&params, &words);
    let point = random_point(&mut rng, nv);
    let dense: Vec<Ext5> = (0..1 << nv).map(|_| rng.ext5()).collect();
    let mut side = |vars: usize| -> Vec<Ext5> { (0..1 << vars).map(|_| rng.ext5()).collect() };
    let (word_split, bit_split) = (Split(side(nv - 3), side(3)), Split(side(4), side(nv - 4)));
    let of = |st: &OuterLab71ProverState| {
        let t = || Transcript::new(b"packed-bits");
        [
            prove_open(&params, st, &point, &mut t()).unwrap(),
            prove_open_linear(&params, st, &dense[..], &mut t()).unwrap(),
            prove_open_linear(&params, st, &word_split, &mut t()).unwrap(),
            prove_open_linear(&params, st, &bit_split, &mut t()).unwrap(),
        ]
    };
    // Weights of one slice, given as terms, are the dense form.
    let t = || Transcript::new(b"packed-bits");
    let whole = prove_open_linear(&params, &packed, &Whole(dense.clone()), &mut t()).unwrap();
    assert!(whole == prove_open_linear(&params, &packed, &dense[..], &mut t()).unwrap(), "another proof of one slice");
    for ((v, a), (w, b)) in of(&packed).into_iter().zip(of(&expanded)) {
        assert_eq!(v, w);
        assert!(a == b, "another proof");
    }
}

#[test]
fn linear_form_opening_and_blinded_mask_claim_and_falsifiers() {
    let _turn = turn();
    let nv = 13;
    let params = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Everyday80, [5u8; 32]).unwrap();
    let mut rng = SplitMix64::new(808);
    let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &words, [6u8; 32]);
    let (p0, p1, c) = (random_point(&mut rng, nv), random_point(&mut rng, nv), rng.ext5());
    let weights = two_point_weights(&p0, &p1, c);

    let (v, proof) = prove_open_linear(&params, &st, &weights[..], &mut Transcript::new(b"outerlab-lin")).unwrap();
    let evals = crate::commit::bit_evals(&params, &words);
    let direct = dsig_field::poly::mle_eval_base(&evals, &p0) + c * dsig_field::poly::mle_eval_base(&evals, &p1);
    assert_eq!(v, direct);
    verify_open_linear(&params, &st.root, &weights[..], v, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"outerlab-lin"))
        .unwrap();
    assert_eq!(
        verify_open_linear(&params, &st.root, &weights[..], v + Ext5::ONE, ColumnKind::Bit, None, &proof, &mut Transcript::new(b"outerlab-lin")),
        Err(OuterLab71VerifyError::SumcheckFinalMismatch)
    );

    // Blinded bridge mask committed inside root + checked in round 0 merged traces!
    let mask_counts = 640usize;
    let mparams = OuterLab71Params::setup_norm1_with_mask_for_tier(nv, mask_counts, SecurityTier::Everyday80, [9u8; 32]).unwrap();
    let masks: Vec<i64> = (0..mask_counts)
        .map(|_| (rng.next_u64() % (2 * BRIDGE_MASK_MAX as u64 + 1)) as i64 - BRIDGE_MASK_MAX)
        .collect();
    let mst = commit_bits_packed_with_mask(&mparams, &words, masks.clone(), [10u8; 32]);
    let mroot = mst.root().clone();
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
    let (mv, mproof) = prove_open_linear_with_mask(&mparams, mst, &weights[..], Some(mc), &mut Transcript::new(b"outerlab-mask")).unwrap();
    verify_open_linear_with_mask(&mparams, &mroot, &weights[..], mv, ColumnKind::Bit, None, Some(mc), &mproof, &mut Transcript::new(b"outerlab-mask"))
        .unwrap();

    let bad_mc = BridgeMaskClaim { eta_powers: &eta_powers, mask_eval: mask_eval + Ext5::ONE };
    assert!(verify_open_linear_with_mask(
        &mparams, &mroot, &weights[..], mv, ColumnKind::Bit, None, Some(bad_mc),
        &mproof, &mut Transcript::new(b"outerlab-mask"),
    ).is_err());
}

#[test]
fn proof_size_report() {
    let _turn = turn();
    for nv in [13usize, 16] {
        let params = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Everyday80, [3u8; 32]).unwrap();
        let mut rng = SplitMix64::new(nv as u64);
        let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
        let st = commit_bits_packed(&params, &packed, [4u8; 32]);
        let point = random_point(&mut rng, nv);
        let (v, pf) = prove_open(&params, &st, &point, &mut Transcript::new(b"size")).unwrap();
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

struct PointEqForm {
    point: Vec<Ext5>,
}

impl crate::prover::LinearForm for PointEqForm {
    fn num_weights(&self) -> usize {
        1usize << self.point.len()
    }

    fn absorb<T: dsig_field::WordChannel>(&self, tr: &mut T) {
        tr.absorb_field(b"outerlab71/test-eq-point", &self.point);
    }

    fn weights(&self) -> Vec<Ext5> {
        dsig_field::poly::eq_table(&self.point)
    }

    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        dsig_field::poly::eq_eval(&self.point, z)
    }
}

#[test]
fn adversarial_completeness_torture() {
    let _turn = turn();
    use dsig_field::fp::P;
    use dsig_field::par;
    use crate::jl::ProveError;
    use crate::outer_lab::ratio_probe;
    use crate::params::LEAF_SCALARS_PER_RING;
    use crate::ternary_bonsai::{PackedTernaryTile, commit_ternary_packed};

    const SEEDS: usize = 128;

    // Saturated 6-limb GeneralFp values:
    // v_sat_pos decomposes in balanced base-2^11 to [+1024, +1024, +1024, +1024, +1024, +31],
    // v_sat_neg decomposes in balanced base-2^11 to [-1023, -1023, -1023, -1023, -1023, -31].
    let mut v_pos_i128 = 31i128 << 55;
    let mut v_neg_i128 = -(31i128 << 55);
    for l in 0..5 {
        v_pos_i128 += 1024i128 << (11 * l);
        v_neg_i128 -= 1023i128 << (11 * l);
    }
    assert!(v_pos_i128 <= ((P - 1) / 2) as i128);
    assert!(-v_neg_i128 <= ((P - 1) / 2) as i128);
    let fp_sat_pos = Fp::new(v_pos_i128 as u64);
    let fp_sat_neg = -Fp::new((-v_neg_i128) as u64);
    let fp_half_p = Fp::new((P - 1) / 2);

    let mut total_failures = 0usize;
    let mut overall_max_jl = 0.0f64;
    let mut overall_max_final = 0.0f64;
    let mut hot_cases: Vec<String> = Vec::new();

    for nv in [12usize, 13, 16, 18] {
        // 1. Norm-1 (`Bit` and `Ternary`)
        let norm1_params = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Everyday80, [0x41u8; 32]).unwrap();
        let num_rings = norm1_params.shape.num_rings();
        let n_col = norm1_params.shape.n_col;

        let bit_cases: [(&str, Vec<u64>); 9] = [
            ("bit_all_zeros", vec![0u64; num_rings]),
            ("bit_all_ones", vec![u64::MAX; num_rings]),
            ("bit_sqwave_32", vec![0x0000_0000_FFFF_FFFFu64; num_rings]),
            ("bit_sqwave_48", vec![0x0000_FFFF_FFFF_FFFFu64; num_rings]),
            ("bit_sqwave_49", vec![0x0001_FFFF_FFFF_FFFFu64; num_rings]),
            ("bit_sqwave_hi32", vec![0xFFFF_FFFF_0000_0000u64; num_rings]),
            ("bit_alternating", vec![0x5555_5555_5555_5555u64; num_rings]),
            ("bit_phase_shifted_cols", {
                (0..num_rings)
                    .map(|r_idx| {
                        let col = r_idx % n_col;
                        let mut word = 0u64;
                        for k in 0..64usize {
                            if (k + col) % 71 < 35 {
                                word |= 1u64 << k;
                            }
                        }
                        word
                    })
                    .collect()
            }),
            ("bit_single_row_sq49", {
                let mut w = vec![0u64; num_rings];
                w[..n_col].fill(0x0001_FFFF_FFFF_FFFFu64);
                w
            }),
        ];

        for (label, words) in &bit_cases {
            let st = commit_bits_packed(&norm1_params, words, [0x42u8; 32]);
            ratio_probe::reset();
            let outcomes: Vec<Result<(), ProveError>> = par::map_range(SEEDS, 1, |seed_idx| {
                let mut rng = SplitMix64::new(0xB170_0000_0000u64 ^ ((nv as u64) << 16) ^ (seed_idx as u64));
                let pt = random_point(&mut rng, nv);
                let mut tr = Transcript::new(b"torture-bit");
                tr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                let (v, pf) = prove_open(&norm1_params, &st, &pt, &mut tr)?;
                let mut vtr = Transcript::new(b"torture-bit");
                vtr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                verify_open(&norm1_params, &st.root, &pt, v, ColumnKind::Bit, None, &pf, &mut vtr)
                    .expect("honest bit proof must verify");
                if seed_idx == 0 {
                    let wire = pf.to_bytes();
                    let decoded = crate::prover::OuterLab71Proof::from_bytes(&norm1_params, ColumnKind::Bit, &wire)
                        .expect("canonical wire roundtrip");
                    assert_eq!(decoded, pf);
                }
                Ok(())
            });
            let (max_jl, max_fin) = ratio_probe::read();
            let jl_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::JlProjection { .. }))).count();
            let fin_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::FinalL2 { .. }))).count();
            let errs = outcomes.iter().filter(|r| r.is_err()).count();
            total_failures += errs;
            overall_max_jl = overall_max_jl.max(max_jl);
            overall_max_final = overall_max_final.max(max_fin);
            if errs > 0 || max_jl > 0.80 || max_fin > 0.80 {
                hot_cases.push(format!(
                    "nv={nv} {label}: errs={errs}/{SEEDS} (jl={jl_errs}, fin={fin_errs}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
                ));
            }
            eprintln!(
                "[torture] nv={nv:2} {label:<24} errs={errs:3}/{SEEDS} (jl={jl_errs:2}, fin={fin_errs:2}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
            );
        }

        // 2. Ternary (`[-1, 0, +1]`, including `[+1; 35] || [-1; 29]` fundamental mode concentrator)
        let pos_35 = (1u64 << 35) - 1;
        let neg_29 = !pos_35;
        let mut dense_rng = SplitMix64::new(0xD3A5_0000 ^ nv as u64);
        let dense_pos: Vec<u64> = (0..num_rings).map(|_| dense_rng.next_u64()).collect();
        let dense_neg: Vec<u64> = dense_pos.iter().map(|&p| !p).collect();
        let tern_cases: [(&str, Vec<u64>, Vec<u64>); 5] = [
            ("tern_all_pos1", vec![u64::MAX; num_rings], vec![0u64; num_rings]),
            ("tern_sqwave_35_29", vec![pos_35; num_rings], vec![neg_29; num_rings]),
            (
                "tern_alternating",
                vec![0x5555_5555_5555_5555u64; num_rings],
                vec![0xAAAA_AAAA_AAAA_AAAAu64; num_rings],
            ),
            ("tern_dense_iid_pm1", dense_pos, dense_neg),
            ("tern_single_row_35_29", {
                let mut p = vec![0u64; num_rings];
                p[..n_col].fill(pos_35);
                p
            }, {
                let mut n = vec![0u64; num_rings];
                n[..n_col].fill(neg_29);
                n
            }),
        ];

        for (label, pos_words, neg_words) in tern_cases {
            let tile = PackedTernaryTile {
                rows: 1,
                cols: 1usize << nv,
                num_rings_padded: num_rings,
                pos_words,
                neg_words,
            };
            let (st, _) = commit_ternary_packed(&norm1_params, &tile, [0x43u8; 32]);
            ratio_probe::reset();
            let outcomes: Vec<Result<(), ProveError>> = par::map_range(SEEDS, 1, |seed_idx| {
                let mut rng = SplitMix64::new(0x7E24_0000_0000u64 ^ ((nv as u64) << 16) ^ (seed_idx as u64));
                let pt = random_point(&mut rng, nv);
                let mut tr = Transcript::new(b"torture-tern");
                tr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                let (v, pf) = prove_open(&norm1_params, &st, &pt, &mut tr)?;
                let mut vtr = Transcript::new(b"torture-tern");
                vtr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                verify_open(&norm1_params, &st.root, &pt, v, ColumnKind::Ternary, None, &pf, &mut vtr)
                    .expect("honest ternary proof must verify");
                if seed_idx == 0 {
                    let wire = pf.to_bytes();
                    let decoded = crate::prover::OuterLab71Proof::from_bytes(&norm1_params, ColumnKind::Ternary, &wire)
                        .expect("canonical wire roundtrip");
                    assert_eq!(decoded, pf);
                }
                Ok(())
            });
            let (max_jl, max_fin) = ratio_probe::read();
            let jl_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::JlProjection { .. }))).count();
            let fin_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::FinalL2 { .. }))).count();
            let errs = outcomes.iter().filter(|r| r.is_err()).count();
            total_failures += errs;
            overall_max_jl = overall_max_jl.max(max_jl);
            overall_max_final = overall_max_final.max(max_fin);
            if errs > 0 || max_jl > 0.80 || max_fin > 0.80 {
                hot_cases.push(format!(
                    "nv={nv} {label}: errs={errs}/{SEEDS} (jl={jl_errs}, fin={fin_errs}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
                ));
            }
            eprintln!(
                "[torture] nv={nv:2} {label:<24} errs={errs:3}/{SEEDS} (jl={jl_errs:2}, fin={fin_errs:2}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
            );
        }

        // 3. Blinded bridge mask (`with_mask`, `mask_counts = 1280`)
        let mask_counts = 1280usize;
        let mask_params = OuterLab71Params::setup_norm1_with_mask_for_tier(nv, mask_counts, SecurityTier::Everyday80, [0x44u8; 32]).unwrap();
        let m_rings = mask_params.shape.num_rings();
        let m_ncol = mask_params.shape.n_col;
        let masks_sqwave: Vec<i64> = (0..mask_counts)
            .map(|idx| if (idx % DEG71) < 35 { BRIDGE_MASK_MAX } else { -BRIDGE_MASK_MAX })
            .collect();
        let mut mask_rng = SplitMix64::new(0xAA55_0000 ^ nv as u64);
        let eta = mask_rng.ext5();
        let eta_powers: Vec<Ext5> = core::iter::successors(Some(Ext5::ONE), |p| Some(*p * eta))
            .take(mask_counts)
            .collect();
        let mask_eval: Ext5 = masks_sqwave
            .iter()
            .zip(&eta_powers)
            .map(|(&m, &ep)| ep.mul_base(fp_from_signed(m)))
            .sum();

        let mask_cases: [(&str, Vec<u64>); 5] = [
            ("mask_all_zeros", vec![0u64; m_rings]),
            ("mask_all_ones", vec![u64::MAX; m_rings]),
            ("mask_sqwave_32", vec![0x0000_0000_FFFF_FFFFu64; m_rings]),
            ("mask_sqwave_49", vec![0x0001_FFFF_FFFF_FFFFu64; m_rings]),
            ("mask_single_row_sq49", {
                let mut w = vec![0u64; m_rings];
                w[..m_ncol].fill(0x0001_FFFF_FFFF_FFFFu64);
                w
            }),
        ];

        for (label, words) in &mask_cases {
            let st = commit_bits_packed_with_mask(&mask_params, words, masks_sqwave.clone(), [0x45u8; 32]);
            ratio_probe::reset();
            let outcomes: Vec<Result<(), ProveError>> = par::map_range(SEEDS, 1, |seed_idx| {
                let mut rng = SplitMix64::new(0x9A5C_0000_0000u64 ^ ((nv as u64) << 16) ^ (seed_idx as u64));
                let form = PointEqForm { point: random_point(&mut rng, nv) };
                let mc = BridgeMaskClaim { eta_powers: &eta_powers, mask_eval };
                let mut tr = Transcript::new(b"torture-mask");
                tr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                let (v, pf) = crate::prover::prove_open_linear_with_mask_ref(&mask_params, &st.state, &form, Some(mc), &mut tr)?;
                let mut vtr = Transcript::new(b"torture-mask");
                vtr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                verify_open_linear_with_mask(
                    &mask_params,
                    st.root(),
                    &form,
                    v,
                    ColumnKind::Bit,
                    None,
                    Some(mc),
                    &pf,
                    &mut vtr,
                )
                .expect("honest masked bit proof must verify");
                Ok(())
            });
            let (max_jl, max_fin) = ratio_probe::read();
            let jl_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::JlProjection { .. }))).count();
            let fin_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::FinalL2 { .. }))).count();
            let errs = outcomes.iter().filter(|r| r.is_err()).count();
            total_failures += errs;
            overall_max_jl = overall_max_jl.max(max_jl);
            overall_max_final = overall_max_final.max(max_fin);
            if errs > 0 || max_jl > 0.80 || max_fin > 0.80 {
                hot_cases.push(format!(
                    "nv={nv} {label}: errs={errs}/{SEEDS} (jl={jl_errs}, fin={fin_errs}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
                ));
            }
            eprintln!(
                "[torture] nv={nv:2} {label:<24} errs={errs:3}/{SEEDS} (jl={jl_errs:2}, fin={fin_errs:2}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
            );
        }

        // 4. GeneralFp (saturated balanced limbs & correlated square-wave concentrators)
        let fp_params = OuterLab71Params::setup_for_tier(nv, SecurityTier::Everyday80, [0x46u8; 32]).unwrap();
        let n_scalars = fp_params.shape.num_scalars();
        let fp_row_scalars = fp_params.shape.n_col * LEAF_SCALARS_PER_RING;

        let sqwave_fp: Vec<Fp> = (0..n_scalars)
            .map(|idx| if (idx & 63) < 35 { fp_sat_pos } else { fp_sat_neg })
            .collect();
        let alt_fp: Vec<Fp> = (0..n_scalars)
            .map(|idx| if (idx & 1) == 0 { fp_sat_pos } else { fp_sat_neg })
            .collect();
        let mut single_row_fp = vec![Fp::ZERO; n_scalars];
        single_row_fp[..fp_row_scalars].copy_from_slice(&sqwave_fp[..fp_row_scalars]);

        let fp_cases: [(&str, Vec<Fp>); 5] = [
            ("fp_const_half_p", vec![fp_half_p; n_scalars]),
            ("fp_sat_all_pos1024", vec![fp_sat_pos; n_scalars]),
            ("fp_sat_sqwave_35_29", sqwave_fp),
            ("fp_sat_alternating", alt_fp),
            ("fp_single_row_sqwave", single_row_fp),
        ];

        for (label, evals) in &fp_cases {
            let st = commit_fp_int16(&fp_params, evals, [0x47u8; 32]);
            ratio_probe::reset();
            let outcomes: Vec<Result<(), ProveError>> = par::map_range(SEEDS, 1, |seed_idx| {
                let mut rng = SplitMix64::new(0xF661_0000_0000u64 ^ ((nv as u64) << 16) ^ (seed_idx as u64));
                let pt = random_point(&mut rng, nv);
                let mut tr = Transcript::new(b"torture-fp");
                tr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                let (v, pf) = prove_open(&fp_params, &st, &pt, &mut tr)?;
                let mut vtr = Transcript::new(b"torture-fp");
                vtr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                verify_open(&fp_params, &st.root, &pt, v, ColumnKind::GeneralFp, None, &pf, &mut vtr)
                    .expect("honest GeneralFp proof must verify");
                if seed_idx == 0 {
                    let wire = pf.to_bytes();
                    let decoded = crate::prover::OuterLab71Proof::from_bytes(&fp_params, ColumnKind::GeneralFp, &wire)
                        .expect("canonical wire roundtrip");
                    assert_eq!(decoded, pf);
                }
                Ok(())
            });
            let (max_jl, max_fin) = ratio_probe::read();
            let jl_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::JlProjection { .. }))).count();
            let fin_errs = outcomes.iter().filter(|r| matches!(r, Err(ProveError::FinalL2 { .. }))).count();
            let errs = outcomes.iter().filter(|r| r.is_err()).count();
            total_failures += errs;
            overall_max_jl = overall_max_jl.max(max_jl);
            overall_max_final = overall_max_final.max(max_fin);
            if errs > 0 || max_jl > 0.80 || max_fin > 0.80 {
                hot_cases.push(format!(
                    "nv={nv} {label}: errs={errs}/{SEEDS} (jl={jl_errs}, fin={fin_errs}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
                ));
            }
            eprintln!(
                "[torture] nv={nv:2} {label:<24} errs={errs:3}/{SEEDS} (jl={jl_errs:2}, fin={fin_errs:2}) max_jl={max_jl:.4} max_fin={max_fin:.4}"
            );
        }
    }

    eprintln!(
        "[torture-summary] total_failures={total_failures} overall_max_jl={overall_max_jl:.4} overall_max_final={overall_max_final:.4} hot_cases={}",
        hot_cases.len()
    );
    for hc in &hot_cases {
        eprintln!("  HOT: {hc}");
    }
    assert_eq!(total_failures, 0, "adversarial completeness failures: {hot_cases:#?}");
    assert!(
        overall_max_jl <= 0.80 && overall_max_final <= 0.80,
        "observed ratio exceeded 0.80 safety margin (max_jl={overall_max_jl:.4}, max_final={overall_max_final:.4}): {hot_cases:#?}"
    );
}

#[test]
fn adversarial_completeness_torture_standard128() {
    let _turn = turn();
    use dsig_field::par;
    use crate::jl::ProveError;
    use crate::outer_lab::ratio_probe;
    use crate::ring71::root_hermite_delta0_ring71;
    use crate::ternary_bonsai::{PackedTernaryTile, commit_ternary_packed};

    const SEEDS: usize = 128;
    let mut total_failures = 0usize;
    let mut overall_max_jl = 0.0f64;
    let mut overall_max_final = 0.0f64;

    for nv in [12usize, 16] {
        let params = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Standard128, [0x61u8; 32]).unwrap();
        assert_eq!(params.shape.tier, SecurityTier::Standard128);
        assert!(root_hermite_delta0_ring71(params.shape.beta_b_sq, params.shape.kappa_0) <= 1.003409);
        assert!(root_hermite_delta0_ring71(params.shape.beta_a_sq, params.shape.kappa_1) <= 1.003409);
        for rp in &params.lab_plan_norm1.rounds {
            assert!(root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a) <= 1.003409);
            if rp.rank_o > 0 {
                assert!(root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o) <= 1.003409);
            }
        }

        let num_rings = params.shape.num_rings();
        let n_col = params.shape.n_col;
        let bit_cases: [(&str, Vec<u64>); 5] = [
            ("s128_bit_all_zeros", vec![0u64; num_rings]),
            ("s128_bit_all_ones", vec![u64::MAX; num_rings]),
            ("s128_bit_sqwave_49", vec![0x0001_FFFF_FFFF_FFFFu64; num_rings]),
            ("s128_bit_alternating", vec![0x5555_5555_5555_5555u64; num_rings]),
            ("s128_bit_single_row_sq49", {
                let mut w = vec![0u64; num_rings];
                w[..n_col].fill(0x0001_FFFF_FFFF_FFFFu64);
                w
            }),
        ];
        for (label, words) in &bit_cases {
            let st = commit_bits_packed(&params, words, [0x62u8; 32]);
            ratio_probe::reset();
            let outcomes: Vec<Result<(), ProveError>> = par::map_range(SEEDS, 1, |seed_idx| {
                let mut rng = SplitMix64::new(0x5128_B170_0000u64 ^ ((nv as u64) << 16) ^ (seed_idx as u64));
                let pt = random_point(&mut rng, nv);
                let mut tr = Transcript::new(b"torture-s128-bit");
                tr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                let (v, pf) = prove_open(&params, &st, &pt, &mut tr)?;
                let mut vtr = Transcript::new(b"torture-s128-bit");
                vtr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
                verify_open(&params, &st.root, &pt, v, ColumnKind::Bit, None, &pf, &mut vtr)
                    .expect("honest Standard128 bit proof must verify");
                if seed_idx == 0 {
                    let wire = pf.to_bytes();
                    let decoded = crate::prover::OuterLab71Proof::from_bytes(&params, ColumnKind::Bit, &wire)
                        .expect("Standard128 canonical wire roundtrip");
                    assert_eq!(decoded, pf);
                }
                Ok(())
            });
            let (max_jl, max_fin) = ratio_probe::read();
            let errs = outcomes.iter().filter(|r| r.is_err()).count();
            total_failures += errs;
            overall_max_jl = overall_max_jl.max(max_jl);
            overall_max_final = overall_max_final.max(max_fin);
            eprintln!(
                "[torture-s128] nv={nv:2} {label:<26} errs={errs:3}/{SEEDS} max_jl={max_jl:.4} max_fin={max_fin:.4}"
            );
        }

        // Correlated ternary square-wave `[+1; 35] || [-1; 29]` (worst-case Phi_71 mode concentrator).
        let pos_35 = (1u64 << 35) - 1;
        let neg_29 = !pos_35;
        let tile = PackedTernaryTile {
            rows: 1,
            cols: 1usize << nv,
            num_rings_padded: num_rings,
            pos_words: vec![pos_35; num_rings],
            neg_words: vec![neg_29; num_rings],
        };
        let (st, _) = commit_ternary_packed(&params, &tile, [0x63u8; 32]);
        ratio_probe::reset();
        let outcomes: Vec<Result<(), ProveError>> = par::map_range(SEEDS, 1, |seed_idx| {
            let mut rng = SplitMix64::new(0x5128_7E24_0000u64 ^ ((nv as u64) << 16) ^ (seed_idx as u64));
            let pt = random_point(&mut rng, nv);
            let mut tr = Transcript::new(b"torture-s128-tern");
            tr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
            let (v, pf) = prove_open(&params, &st, &pt, &mut tr)?;
            let mut vtr = Transcript::new(b"torture-s128-tern");
            vtr.absorb(b"seed", &(seed_idx as u64).to_le_bytes());
            verify_open(&params, &st.root, &pt, v, ColumnKind::Ternary, None, &pf, &mut vtr)
                .expect("honest Standard128 ternary proof must verify");
            Ok(())
        });
        let (max_jl, max_fin) = ratio_probe::read();
        let errs = outcomes.iter().filter(|r| r.is_err()).count();
        total_failures += errs;
        overall_max_jl = overall_max_jl.max(max_jl);
        overall_max_final = overall_max_final.max(max_fin);
        eprintln!(
            "[torture-s128] nv={nv:2} s128_tern_sqwave_35_29     errs={errs:3}/{SEEDS} max_jl={max_jl:.4} max_fin={max_fin:.4}"
        );
    }

    assert_eq!(total_failures, 0, "Standard128 correlated-witness torture failures");
    assert!(
        overall_max_jl <= 0.80 && overall_max_final <= 0.80,
        "Standard128 safety margin exceeded: max_jl={overall_max_jl:.4}, max_final={overall_max_final:.4}"
    );
}

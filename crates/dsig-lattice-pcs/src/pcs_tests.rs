//! End-to-end completeness, pay-per-nonzero equivalence, parameter/kind binding, and adversarial
//! mutation tests for the `Akita` + `LaBRADOR` opening.

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;

use crate::commit::{commit_bits_packed, commit_fp, commit_raw_limbs, commit_sparse_ones};
use crate::labrador::LabradorError;
use crate::params::{AkitaParams, ColumnKind};
use crate::prover::{prove_open, prove_open_linear};
use crate::ring64::{Ring64Coeff, Ring64Ntt, fp_from_signed};
use crate::verifier::{AkitaVerifyError, verify_open, verify_open_linear};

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

    let mut bad_t1 = proof.clone();
    bad_t1.tier1_e4[1][0][2] += Ext5::ONE;
    assert!(run(&bad_t1, v_claim).is_err());

    let mut bad_ring = proof.clone();
    bad_ring.eval_rings[2][1] = bad_ring.eval_rings[2][1].add(&Ring64Ntt::ONE);
    assert!(run(&bad_ring, v_claim).is_err());

    let mut bad_final_w = proof.clone();
    bad_final_w.labrador.final_witness[0] ^= 1;
    assert!(matches!(run(&bad_final_w, v_claim), Err(AkitaVerifyError::Labrador(_))));

    let mut bad_blocks = proof.clone();
    bad_blocks.labrador.initial_blocks[0].0[0] = bad_blocks.labrador.initial_blocks[0].0[0].add(&Ring64Ntt::ONE);
    assert!(matches!(run(&bad_blocks, v_claim), Err(AkitaVerifyError::Labrador(_))));

    let mut short = proof.clone();
    let ring_bytes = 8 * short.labrador.final_witness[0] as usize;
    let keep = short.labrador.final_witness.len() - ring_bytes;
    short.labrador.final_witness.truncate(keep);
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

/// A public weight table that is not an `eq` table: the sum of two `eq` tables scaled by `c`.
fn two_point_weights(p0: &[Ext5], p1: &[Ext5], c: Ext5) -> Vec<Ext5> {
    let (e0, e1) = (dsig_field::poly::eq_table(p0), dsig_field::poly::eq_table(p1));
    e0.iter().zip(&e1).map(|(&a, &b)| a + c * b).collect()
}

#[test]
fn linear_form_opening_of_a_bit_column_and_its_teeth() {
    let nv = 13;
    let params = AkitaParams::setup_norm1(nv, [5u8; 32]).unwrap();
    let mut rng = SplitMix64::new(808);
    let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st = commit_bits_packed(&params, &words, [6u8; 32]);
    let (p0, p1, c) = (random_point(&mut rng, nv), random_point(&mut rng, nv), rng.ext5());
    let weights = two_point_weights(&p0, &p1, c);
    let w_at = |z: &[Ext5]| dsig_field::poly::eq_eval(&p0, z) + c * dsig_field::poly::eq_eval(&p1, z);

    let (v, proof) = prove_open_linear(&params, &st, weights, &mut Transcript::new(b"akita-lin"));
    // The claimed value is the form of the committed bits, not of anything else.
    let direct = dsig_field::poly::mle_eval_base(&st.evals, &p0) + c * dsig_field::poly::mle_eval_base(&st.evals, &p1);
    assert_eq!(v, direct);
    let check = |v: Ext5, w: &dyn Fn(&[Ext5]) -> Ext5, proof: &crate::prover::AkitaProof| {
        verify_open_linear(&params, &st.root, w, v, ColumnKind::Bit, None, proof, &mut Transcript::new(b"akita-lin"))
    };
    check(v, &w_at, &proof).unwrap();

    // Tooth: a wrong value of the form.
    assert_eq!(check(v + Ext5::ONE, &w_at, &proof), Err(AkitaVerifyError::SumcheckFinalMismatch));
    // Tooth: the honest proof against a different form (the second point dropped). A verifier
    // that ignored `weight_at` would accept this.
    let other = |z: &[Ext5]| dsig_field::poly::eq_eval(&p0, z);
    assert_eq!(check(v, &other, &proof), Err(AkitaVerifyError::SumcheckFinalMismatch));
    // Tooth: a point opening is not a linear-form opening of the same value (the headers differ),
    // so one cannot be replayed as the other.
    let (v_pt, pt_proof) = prove_open(&params, &st, &p0, &mut Transcript::new(b"akita-lin"));
    assert!(check(v_pt, &other, &pt_proof).is_err());
    // Tooth: a tampered final value of the committed polynomial.
    let mut bad = proof.clone();
    bad.sumcheck_final += Ext5::ONE;
    assert!(check(v, &w_at, &bad).is_err());
}

#[test]
fn linear_form_opening_of_a_general_column() {
    let nv = 12;
    let params = AkitaParams::setup(nv, [15u8; 32]).unwrap();
    let mut rng = SplitMix64::new(909);
    let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
    let st = commit_fp(&params, &evals, [16u8; 32]);
    let (p0, p1, c) = (random_point(&mut rng, nv), random_point(&mut rng, nv), rng.ext5());
    let w_at = |z: &[Ext5]| dsig_field::poly::eq_eval(&p0, z) + c * dsig_field::poly::eq_eval(&p1, z);
    let (v, proof) = prove_open_linear(&params, &st, two_point_weights(&p0, &p1, c), &mut Transcript::new(b"akita-lin"));
    verify_open_linear(&params, &st.root, w_at, v, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"akita-lin"))
        .unwrap();
    assert!(
        verify_open_linear(&params, &st.root, w_at, v + Ext5::ONE, ColumnKind::GeneralFp, None, &proof, &mut Transcript::new(b"akita-lin"))
            .is_err()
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

/// Known-answer digests: commitments, proofs and the prover's continuation challenge are pinned
/// for fixed seeds, so prover refactors that must not change the proof are checked byte for byte.
mod kat {
    use super::*;
    use crate::commit::AkitaProverState;
    use crate::labrador::{LabradorCrs, LabradorProof, LIN_LANES, labrador_commit, prove_labrador};
    use crate::prover::AkitaProof;
    use crate::ternary_bonsai::{PackedTernaryTile, commit_ternary_packed};

    fn hex(tr: &mut Transcript) -> String {
        (0..4).map(|_| format!("{:016x}", tr.challenge_fp().value())).collect()
    }

    fn labrador_z(pf: &LabradorProof) -> Vec<[i64; crate::ring64::RING_DIM]> {
        let rings = (pf.final_witness.len() - 1) / (8 * pf.final_witness[0] as usize);
        crate::labrador::unpack_final_witness(&pf.final_witness, rings).unwrap()
    }

    fn absorb_labrador(tr: &mut Transcript, pf: &LabradorProof) {
        tr.absorb(b"lab/blocks", format!("{:?}", pf.initial_blocks).as_bytes());
        tr.absorb(b"lab/rounds", format!("{:?}", pf.rounds).as_bytes());
        tr.absorb(b"lab/z", format!("{:?}", labrador_z(pf)).as_bytes());
    }

    fn akita_digest(st: &AkitaProverState, v: Ext5, pf: &AkitaProof, after: &mut Transcript) -> String {
        let mut tr = Transcript::new(b"kat");
        tr.absorb(b"root", &st.root.to_wire_bytes());
        tr.absorb(b"tier1", format!("{:?}", st.tier1).as_bytes());
        tr.absorb(b"counts", format!("{} {}", st.tier1_muls, st.tier1_adds).as_bytes());
        tr.absorb_ext(b"v", &[v]);
        tr.absorb(
            b"pf",
            format!(
                "{:?}{:?}{:?}{:?}{:?}{:?}{:?}{:?}",
                pf.kind,
                pf.weight,
                pf.sumcheck_msgs,
                pf.sumcheck_p4,
                pf.sumcheck_final,
                pf.tier0_e4,
                pf.tier1_e4,
                pf.eval_rings
            )
            .as_bytes(),
        );
        absorb_labrador(&mut tr, &pf.labrador);
        tr.absorb(b"after", hex(after).as_bytes());
        hex(&mut tr)
    }

    fn open_and_digest(params: &AkitaParams, st: &AkitaProverState, kind: ColumnKind, seed: u64) -> (String, usize) {
        let mut rng = SplitMix64::new(seed);
        let point = random_point(&mut rng, params.shape.num_vars);
        let mut tr = Transcript::new(b"kat-open");
        let (v, pf) = prove_open(params, st, &point, &mut tr);
        verify_open(params, &st.root, &point, v, kind, None, &pf, &mut Transcript::new(b"kat-open")).unwrap();
        (akita_digest(st, v, &pf, &mut tr), pf.wire_bytes())
    }

    fn report(name: &str, got: &(String, usize), want: &str) {
        eprintln!("kat {name}: digest={} wire_bytes={}", got.0, got.1);
        assert_eq!(got.0, want, "{name} digest changed");
    }

    #[test]
    fn kat_akita_general_fp() {
        let params = AkitaParams::setup(12, [1u8; 32]).unwrap();
        let mut rng = SplitMix64::new(10);
        let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
        let st = commit_fp(&params, &evals, [2u8; 32]);
        report("general_fp", &open_and_digest(&params, &st, ColumnKind::GeneralFp, 11), "0c687137f9e0dc20082031e9332b3a8d10227fb84348575b13262e3f32b3439a");
    }

    #[test]
    fn kat_akita_bits_and_sparse() {
        let params = AkitaParams::setup_norm1(12, [3u8; 32]).unwrap();
        let mut rng = SplitMix64::new(20);
        let packed: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64() & rng.next_u64()).collect();
        let st = commit_bits_packed(&params, &packed, [4u8; 32]);
        report("bits", &open_and_digest(&params, &st, ColumnKind::Bit, 21), "0887650fc500a5f10ef26bd467c94a47043c371cb6ba693d05779df159329cd2");
        let ones: Vec<usize> = (0..40).map(|i| (i * 977 + 5) % params.shape.num_scalars()).collect();
        let st = commit_sparse_ones(&params, &ones, [5u8; 32]);
        report("sparse", &open_and_digest(&params, &st, ColumnKind::Bit, 22), "1b74588995407cf70cd8738c8c6e39a1172dbea04d556e4910a6fe1537557a2c");
    }

    #[test]
    fn kat_akita_ternary() {
        let params = AkitaParams::setup_norm1(12, [6u8; 32]).unwrap();
        let tile = PackedTernaryTile::sample_bonsai_tile(1, 3000, 12, 0x5eed);
        let (st, stats) = commit_ternary_packed(&params, &tile, [7u8; 32]);
        eprintln!("kat ternary stats: {stats:?}");
        report("ternary", &open_and_digest(&params, &st, ColumnKind::Ternary, 23), "0aed0becb76724b6164eb92c6e81988908bc7e3d756e3f07178d2300e7094e1a");
    }

    #[test]
    fn kat_labrador_three_rounds() {
        let n0: usize = 2600;
        let mut rng = SplitMix64::new(30);
        let crs = LabradorCrs::setup(n0.div_ceil(crate::labrador::LAB_ARITY), [8u8; 32]);
        let witness: Vec<Ring64Coeff> = (0..n0)
            .map(|_| Ring64Coeff::from_signed(core::array::from_fn(|_| (rng.next_u64() % 2049) as i64 - 1024)))
            .collect();
        let lanes: [Vec<Ring64Ntt>; LIN_LANES] =
            core::array::from_fn(|_| (0..n0).map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp()))).collect());
        let w_ntt: Vec<Ring64Ntt> = witness.iter().map(Ring64Coeff::to_ntt).collect();
        let rhs = core::array::from_fn(|k| crate::ring64::dot_ring_ntt(&lanes[k], &w_ntt));
        let mut tr = Transcript::new(b"kat-lab");
        let committed = labrador_commit(&crs, &mut tr, &witness);
        let pf = prove_labrador(&crs, &mut tr, committed, lanes, rhs);
        assert_eq!(pf.rounds.len(), 3);
        let mut d = Transcript::new(b"kat");
        absorb_labrador(&mut d, &pf);
        d.absorb(b"after", hex(&mut tr).as_bytes());
        report("labrador", &(hex(&mut d), pf.wire_bytes()), "0d6ec0d321742dd10f1415a3b92463301ce2be59306fb5ca045b4691a7092cd7");
    }
}

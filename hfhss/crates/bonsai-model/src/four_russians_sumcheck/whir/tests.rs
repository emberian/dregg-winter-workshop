// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::four_russians_sumcheck::{
    fp_from_i128, fp_from_i64, prove_matmul_sumcheck, prove_vrf_inverse_cdf, verify_matmul_sumcheck_transcript,
    verify_vrf_inverse_cdf, ProbMerkleSumTree, VrfServerCommitment,
};
use dsig_field::poly::mle_eval_base;
use std::time::Instant;

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

fn trits(rows: usize, cols: usize, seed: u64) -> Vec<i8> {
    let mut s = seed ^ 0x9e37_79b9_7f4a_7c15;
    (0..rows * cols).map(|_| (lcg(&mut s) % 3) as i8 - 1).collect()
}

/// A `PTQ1_0`-style matrix: trits and exact dyadic `f16 * 2^24` group-128 scales.
fn scaled(rows: usize, cols: usize, seed: u64) -> PackedFourRussiansTernary {
    // f16 bits of 0.0137, 0.0254, 0.031, -0.0198, 0.0625
    let palette: [u16; 5] = [0x2303, 0x2680, 0x27F0, 0xA511, 0x2C00];
    let groups = cols / PTQ1_0_BLOCK_ELEMS;
    let mut s = seed;
    let scales = (0..rows * groups)
        .map(|_| super::super::f16_to_exact_dyadic_i64(palette[(lcg(&mut s) % 5) as usize]).unwrap())
        .collect();
    PackedFourRussiansTernary::from_trits_with_group128_scales(rows, cols, &trits(rows, cols, seed), scales).unwrap()
}

fn unscaled(rows: usize, cols: usize, seed: u64) -> PackedFourRussiansTernary {
    PackedFourRussiansTernary::from_trits(rows, cols, &trits(rows, cols, seed)).unwrap()
}

fn acts(len: usize, seed: u64) -> Vec<i64> {
    let mut s = seed ^ 0xbf58_476d_1ce4_e5b9;
    (0..len).map(|_| ((lcg(&mut s) & 0xFFFF) as i64) - 32768).collect()
}

/// `(X, Y)` in `Fp` for `t` tokens through `w`.
fn block(w: &PackedFourRussiansTernary, t: usize, seed: u64) -> (Vec<Fp>, Vec<Fp>) {
    let x = acts(t * w.cols(), seed);
    let y = w.cleartext_gemm_i128(&x, t);
    (x.iter().map(|&v| fp_from_i64(v)).collect(), y.iter().map(|&v| fp_from_i128(v)).collect())
}

fn ext_point(n: usize, label: &[u8]) -> Vec<B61Ext5> {
    FourRussiansTranscript::new(label).challenge_vec(b"p", n)
}

/// Every matrix of the joint table is addressed exactly by its slot point, scaled or not, at
/// non-power-of-two shapes.
#[test]
fn table_layout_points_open_each_matrix_of_the_joint_table() {
    let mats = vec![unscaled(13, 200, 1), scaled(20, 256, 2), scaled(64, 128, 3), unscaled(5, 7, 4)];
    let cp = WhirModelCheckpoint::new(mats).unwrap();
    let table = cp.effective_weight_table();
    assert_eq!(table.len(), 1 << cp.layout().num_vars);
    for (i, s) in cp.layout().slots.iter().enumerate() {
        assert_eq!(s.offset % (1usize << s.vars()), 0, "slot aligned to its size");
        let r_n = ext_point(s.row_vars, b"rn");
        let r_k = ext_point(s.col_vars, b"rk");
        let via_table = mle_eval_base(&table, &cp.layout().point(i, &r_n, &r_k));
        assert_eq!(via_table, eval_w_mle_point(cp.matrix(i), &r_n, &r_k), "matrix {i}");
    }
}

fn checkpoint() -> WhirModelCheckpoint {
    let mut cp = WhirModelCheckpoint::new(vec![scaled(48, 256, 11), unscaled(20, 130, 12), scaled(256, 128, 13)]).unwrap();
    cp.commit().unwrap();
    cp
}

fn prove_verify(
    cp: &WhirModelCheckpoint,
    blocks: &[PrefillProjection<'_>],
    auth: WeightAuth,
    binding: ActivationBinding,
) -> (BatchedPrefillProof, Result<(), SumcheckVerifyError>) {
    let mut tp = FourRussiansTranscript::new(b"prefill-test");
    let proof = prove_batched_prefill_four_russians_whir(&mut tp, cp, blocks, auth, binding).unwrap();
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    let res = verify(&mut tv, &proof, cp);
    if res.is_ok() {
        assert_eq!(tp.digest(), tv.digest(), "prover and verifier transcripts agree");
    }
    (proof, res)
}

fn verify(tv: &mut FourRussiansTranscript, proof: &BatchedPrefillProof, cp: &WhirModelCheckpoint) -> Result<(), SumcheckVerifyError> {
    match proof.weight_auth {
        WeightAuth::WhirCheckpoint => verify_batched_prefill_four_russians_whir(tv, proof, cp.public().unwrap()),
        WeightAuth::OpenWeight => verify_batched_prefill_four_russians_open_weight(tv, proof, cp),
    }
}

const MODES: [(WeightAuth, ActivationBinding); 4] = [
    (WeightAuth::WhirCheckpoint, ActivationBinding::Opened),
    (WeightAuth::WhirCheckpoint, ActivationBinding::WhirCommitted),
    (WeightAuth::OpenWeight, ActivationBinding::Opened),
    (WeightAuth::OpenWeight, ActivationBinding::WhirCommitted),
];

/// A block of three projections (`T = 16, 1, 13`) over three matrices verifies in all four
/// weight/activation modes, with one weight opening for the whole block.
#[test]
fn batched_prefill_verifies_in_every_mode() {
    let cp = checkpoint();
    let (x0, y0) = block(cp.matrix(0), 16, 1);
    let (x1, y1) = block(cp.matrix(1), 1, 2);
    let (x2, y2) = block(cp.matrix(2), 13, 3);
    let blocks = [
        PrefillProjection { matrix_idx: 0, t_tok: 16, x: &x0, y: &y0 },
        PrefillProjection { matrix_idx: 1, t_tok: 1, x: &x1, y: &y1 },
        PrefillProjection { matrix_idx: 2, t_tok: 13, x: &x2, y: &y2 },
    ];
    for (auth, binding) in MODES {
        let (proof, res) = prove_verify(&cp, &blocks, auth, binding);
        res.unwrap_or_else(|e| panic!("{auth:?}/{binding:?}: {e}"));
        assert_eq!(proof.weight_opening.is_some(), auth == WeightAuth::WhirCheckpoint);
        assert_eq!(proof.weight_opening_bytes() == 0, auth == WeightAuth::OpenWeight);
        if binding == ActivationBinding::WhirCommitted {
            assert!(matches!(proof.activations, ActivationOpening::WhirCommitted { .. }));
        }
        // A proof is bound to its verifier's mode.
        let mut tv = FourRussiansTranscript::new(b"prefill-test");
        let wrong = match auth {
            WeightAuth::WhirCheckpoint => verify_batched_prefill_four_russians_open_weight(&mut tv, &proof, &cp),
            WeightAuth::OpenWeight => verify_batched_prefill_four_russians_whir(&mut tv, &proof, cp.public().unwrap()),
        };
        assert!(wrong.is_err());
    }
    // The checkpoint root is reproducible from the weights alone.
    let mut again = checkpoint();
    assert_eq!(again.commit().unwrap(), cp.public().unwrap());
}

/// A prover that forges the output of token `t = 13` of a `T = 16` block is caught, in every mode;
/// so is a verifier-side substitution of that row.
#[test]
fn forged_output_token_in_batch_slot_13_is_rejected() {
    let cp = checkpoint();
    let (x, y) = block(cp.matrix(0), 16, 7);
    let rows = cp.matrix(0).rows();
    let mut y_forged = y.clone();
    y_forged[13 * rows + 5] = y_forged[13 * rows + 5] + Fp::ONE;
    for (auth, binding) in MODES {
        let forged = [PrefillProjection { matrix_idx: 0, t_tok: 16, x: &x, y: &y_forged }];
        let (_, res) = prove_verify(&cp, &forged, auth, binding);
        assert_eq!(res, Err(SumcheckVerifyError::RoundSumMismatch { round: 0 }), "{auth:?}/{binding:?}");
    }
    let honest = [PrefillProjection { matrix_idx: 0, t_tok: 16, x: &x, y: &y }];
    let (mut proof, res) = prove_verify(&cp, &honest, WeightAuth::WhirCheckpoint, ActivationBinding::Opened);
    res.unwrap();
    if let ActivationOpening::Opened { y, .. } = &mut proof.activations {
        y[0][13 * rows + 5] = y[0][13 * rows + 5] + Fp::ONE;
    }
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(verify(&mut tv, &proof, &cp), Err(SumcheckVerifyError::InitialClaimMismatch));
}

/// Weight-side tampering: a mutated checkpoint root, a forged group scale (a different checkpoint),
/// a forged `eval_w`, and a substituted WHIR commitment to activations.
#[test]
fn mutated_weight_root_forged_scale_and_forged_claims_are_rejected() {
    let cp = checkpoint();
    let (x, y) = block(cp.matrix(0), 16, 9);
    let blocks = [PrefillProjection { matrix_idx: 0, t_tok: 16, x: &x, y: &y }];
    let (proof, res) = prove_verify(&cp, &blocks, WeightAuth::WhirCheckpoint, ActivationBinding::Opened);
    res.unwrap();

    // Mutated weight root on the verifier's side, and a mutated out-of-domain value of a row.
    let mut bad_public = cp.public().unwrap().clone();
    bad_public.commitment.root[0] ^= 1;
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(
        verify_batched_prefill_four_russians_whir(&mut tv, &proof, &bad_public),
        Err(SumcheckVerifyError::WeightCommitmentMismatch)
    );
    let mut bad_public = cp.public().unwrap().clone();
    assert_eq!(bad_public.commitment.deep.len() % 8, 0, "a value for each of the eight rows at every point");
    bad_public.commitment.deep[5] = bad_public.commitment.deep[5] + B61Ext5::ONE;
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(
        verify_batched_prefill_four_russians_whir(&mut tv, &proof, &bad_public),
        Err(SumcheckVerifyError::WeightCommitmentMismatch)
    );

    // Forged scale: the prover runs on weights with one group scale changed, under its own
    // commitment (whose root differs from the published one) ...
    let mut forged_m0 = cp.matrix(0).clone();
    let g0 = forged_m0.group_scales_i64().unwrap()[0];
    forged_m0.set_group_scale_i64(0, 0, g0 + 1).unwrap();
    let mut forged_cp =
        WhirModelCheckpoint::new(vec![forged_m0.clone(), cp.matrix(1).clone(), cp.matrix(2).clone()]).unwrap();
    assert_ne!(forged_cp.commit().unwrap().commitment.root, cp.public().unwrap().commitment.root);
    let (fx, fy) = block(&forged_m0, 16, 9);
    let fblocks = [PrefillProjection { matrix_idx: 0, t_tok: 16, x: &fx, y: &fy }];
    let prove_forged = |fcp: &WhirModelCheckpoint, auth| {
        let mut tp = FourRussiansTranscript::new(b"prefill-test");
        prove_batched_prefill_four_russians_whir(&mut tp, fcp, &fblocks, auth, ActivationBinding::Opened).unwrap()
    };
    let fproof = prove_forged(&forged_cp, WeightAuth::WhirCheckpoint);
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(verify(&mut tv, &fproof, &cp), Err(SumcheckVerifyError::WeightCommitmentMismatch));
    // ... and, claiming the published checkpoint from the start (its transcript absorbs the honest
    // digest, so every sumcheck check passes on the forged weights), it is caught by the WHIR
    // opening alone.
    forged_cp.committed.as_mut().unwrap().public = cp.public().unwrap().clone();
    let fproof = prove_forged(&forged_cp, WeightAuth::WhirCheckpoint);
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(verify(&mut tv, &fproof, &cp), Err(SumcheckVerifyError::WeightOpeningMismatch));
    // The open-weight auditor holding the true weights rejects the same forgery.
    forged_cp.open_weight_digest = cp.open_weight_digest();
    let oproof = prove_forged(&forged_cp, WeightAuth::OpenWeight);
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(verify(&mut tv, &oproof, &cp), Err(SumcheckVerifyError::WeightOpeningMismatch));
    // An honest checkpoint with outputs computed under the forged scale fails the sumcheck.
    let hblocks = [PrefillProjection { matrix_idx: 0, t_tok: 16, x: &fx, y: &fy }];
    let mut tp = FourRussiansTranscript::new(b"prefill-test");
    let hproof =
        prove_batched_prefill_four_russians_whir(&mut tp, &cp, &hblocks, WeightAuth::WhirCheckpoint, ActivationBinding::Opened)
            .unwrap();
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(verify(&mut tv, &hproof, &cp), Err(SumcheckVerifyError::RoundSumMismatch { round: 0 }));

    // Forged eval_w.
    let mut p2 = proof.clone();
    p2.projections[0].eval_w = p2.projections[0].eval_w + B61Ext5::ONE;
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert_eq!(verify(&mut tv, &p2, &cp), Err(SumcheckVerifyError::FinalEvaluationMismatch));

    // Substituted activation commitment (succinct mode).
    let (mut p3, res) = prove_verify(&cp, &blocks, WeightAuth::WhirCheckpoint, ActivationBinding::WhirCommitted);
    res.unwrap();
    if let ActivationOpening::WhirCommitted { commitment, .. } = &mut p3.activations {
        commitment.root[3] ^= 1;
    }
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    assert!(verify(&mut tv, &p3, &cp).is_err());
}

/// The token sampled after a batched block is bound to the block's transcript, and the VRF
/// inverse-CDF boundary (padding-mass opening and the CDF interval) cannot be moved.
#[test]
fn vrf_inverse_cdf_boundary_tamper_after_batched_block_is_rejected() {
    let cp = checkpoint();
    let (x, y) = block(cp.matrix(2), 16, 21);
    let blocks = [PrefillProjection { matrix_idx: 2, t_tok: 16, x: &x, y: &y }];
    let mut tp = FourRussiansTranscript::new(b"prefill-test");
    let proof =
        prove_batched_prefill_four_russians_whir(&mut tp, &cp, &blocks, WeightAuth::WhirCheckpoint, ActivationBinding::Opened)
            .unwrap();
    let mut tv = FourRussiansTranscript::new(b"prefill-test");
    verify_batched_prefill_four_russians_whir(&mut tv, &proof, cp.public().unwrap()).unwrap();
    let root = tv.digest();

    // A vocabulary that is not a power of two, so the boundary opening is required.
    let probs: Vec<u64> = (0..1000).map(|i| (i as u64 * 37 % 101) + 1).collect();
    let tree = ProbMerkleSumTree::build(&probs).unwrap();
    let (client, server) = ([0x31u8; 32], [0x32u8; 32]);
    let commit = VrfServerCommitment::commit(&server);
    let vrf = prove_vrf_inverse_cdf(&tree, client, commit, server, tp.digest(), 0).unwrap();
    let check = |v: &VrfInverseCdfProof| verify_vrf_inverse_cdf(v, client, commit, root, tree.root(), tree.total_mass(), 0);
    check(&vrf).unwrap();
    assert!(vrf.boundary_opening.is_some());

    let mut b1 = vrf.clone();
    b1.boundary_opening.as_mut().unwrap().last_token_prob += 1;
    assert!(check(&b1).is_err(), "boundary leaf mass");
    let mut b2 = vrf.clone();
    b2.boundary_opening.as_mut().unwrap().merkle_siblings[0].0 += 1;
    assert!(check(&b2).is_err(), "boundary sibling mass");
    let mut b3 = vrf.clone();
    b3.boundary_opening = None;
    assert!(check(&b3).is_err(), "boundary opening omitted");
    let mut b4 = vrf.clone();
    b4.c_lo = b4.u_t + 1;
    b4.c_hi = b4.c_lo + b4.token_prob;
    assert!(check(&b4).is_err(), "CDF interval moved past u_t");
    // A different block transcript gives a different uniform.
    let mut other = FourRussiansTranscript::new(b"prefill-test-other");
    other.absorb_u64(b"x", 1);
    assert!(verify_vrf_inverse_cdf(&vrf, client, commit, other.digest(), tree.root(), tree.total_mass(), 0).is_err());
}

use crate::four_russians_sumcheck::VrfInverseCdfProof;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// The three-gear table at Bonsai-2B shapes:
/// `cargo test --release -p bonsai-model --lib bench_three_gear_batched_prefill -- --ignored --nocapture`
#[test]
#[ignore]
fn bench_three_gear_batched_prefill() {
    let shapes = [("attn 2048x2048", 2048usize, 2048usize), ("mlp 6144x2048", 6144, 2048)];
    let reps = 5;
    let mats: Vec<PackedFourRussiansTernary> =
        shapes.iter().enumerate().map(|(i, &(_, r, c))| scaled(r, c, 0xB0 + i as u64)).collect();
    let mut cp = WhirModelCheckpoint::new(mats).unwrap();
    let t = Instant::now();
    let public = cp.commit().unwrap().clone();
    println!(
        "CHECKPOINT joint WHIR table 2^{} (both matrices, PTQ1_0 effective weights) commit_ms={:.1} root={:02x?}",
        public.layout.num_vars,
        ms(t),
        &public.commitment.root[..6]
    );
    println!("backend={}", super::super::four_russians_simd_backend());
    println!("| matrix | T | GEMV ms/token | Gear2 prove ms | Gear2 verify ms | Gear2 bytes | Gear3 prove ms | Gear3 verify ms | Gear3 bytes | Gear3 weight-opening bytes | Gear3+WHIR-acts prove ms | verify ms | bytes |");
    for (mi, &(name, rows, cols)) in shapes.iter().enumerate() {
        let w = cp.matrix(mi).clone();
        for tt in [1usize, 16, 64] {
            let x_i = acts(tt * cols, 0x77 + tt as u64);
            let t = Instant::now();
            let mut y_i = Vec::new();
            for _ in 0..reps {
                y_i = w.cleartext_gemm_i128(&x_i, tt);
            }
            let gemv = ms(t) / (reps * tt) as f64;
            let x: Vec<Fp> = x_i.iter().map(|&v| fp_from_i64(v)).collect();
            let y: Vec<Fp> = y_i.iter().map(|&v| fp_from_i128(v)).collect();
            let blocks = [PrefillProjection { matrix_idx: mi, t_tok: tt, x: &x, y: &y }];
            let mut row = Vec::new();
            for (auth, binding) in [
                (WeightAuth::OpenWeight, ActivationBinding::Opened),
                (WeightAuth::WhirCheckpoint, ActivationBinding::Opened),
                (WeightAuth::WhirCheckpoint, ActivationBinding::WhirCommitted),
            ] {
                let (mut pm, mut vm) = (f64::MAX, f64::MAX);
                let mut bytes = (0, 0);
                for _ in 0..reps {
                    let t = Instant::now();
                    let mut tp = FourRussiansTranscript::new(b"bench");
                    let proof = prove_batched_prefill_four_russians_whir(&mut tp, &cp, &blocks, auth, binding).unwrap();
                    pm = pm.min(ms(t));
                    let t = Instant::now();
                    let mut tv = FourRussiansTranscript::new(b"bench");
                    verify(&mut tv, &proof, &cp).unwrap();
                    vm = vm.min(ms(t));
                    bytes = (proof.proof_bytes(), proof.weight_opening_bytes());
                }
                row.push((pm, vm, bytes));
            }
            println!(
                "| {name} | {tt} | {gemv:.3} | {:.2} | {:.2} | {} | {:.2} | {:.2} | {} | {} | {:.2} | {:.2} | {} |",
                row[0].0, row[0].1, row[0].2 .0, row[1].0, row[1].1, row[1].2 .0, row[1].2 .1, row[2].0, row[2].1, row[2].2 .0
            );
        }
        let _ = rows;
    }

    // One block holding both matrices at T = 64: two sumchecks, ONE weight opening.
    let mut data = Vec::new();
    for (mi, &(_, _, cols)) in shapes.iter().enumerate() {
        let x_i = acts(64 * cols, 0x99 + mi as u64);
        let y_i = cp.matrix(mi).cleartext_gemm_i128(&x_i, 64);
        data.push((x_i.iter().map(|&v| fp_from_i64(v)).collect::<Vec<_>>(), y_i.iter().map(|&v| fp_from_i128(v)).collect::<Vec<_>>()));
    }
    let blocks: Vec<PrefillProjection<'_>> = data
        .iter()
        .enumerate()
        .map(|(mi, (x, y))| PrefillProjection { matrix_idx: mi, t_tok: 64, x, y })
        .collect();
    let (mut pm, mut vm, mut bytes) = (f64::MAX, f64::MAX, 0);
    for _ in 0..reps {
        let t = Instant::now();
        let mut tp = FourRussiansTranscript::new(b"bench");
        let proof =
            prove_batched_prefill_four_russians_whir(&mut tp, &cp, &blocks, WeightAuth::WhirCheckpoint, ActivationBinding::Opened).unwrap();
        pm = pm.min(ms(t));
        let t = Instant::now();
        let mut tv = FourRussiansTranscript::new(b"bench");
        verify_batched_prefill_four_russians_whir(&mut tv, &proof, &public).unwrap();
        vm = vm.min(ms(t));
        bytes = proof.proof_bytes();
    }
    println!("JOINT block (attn + mlp, T=64 each, one weight opening): prove_ms={pm:.2} verify_ms={vm:.2} bytes={bytes}");

    // Legacy: per-matrix T = 1 Four-Russians + Standard128 OuterLab71.
    for (mi, &(name, _, cols)) in shapes.iter().enumerate() {
        let w = cp.matrix(mi).clone();
        let t = Instant::now();
        let wc = w.commitment();
        let commit_ms = ms(t);
        let x_i = acts(cols, 0x55);
        let y_i = w.cleartext_gemm_i128(&x_i, 1);
        let x: Vec<Fp> = x_i.iter().map(|&v| fp_from_i64(v)).collect();
        let y: Vec<Fp> = y_i.iter().map(|&v| fp_from_i128(v)).collect();
        let t = Instant::now();
        let mut tp = FourRussiansTranscript::new(b"bench");
        let proof = prove_matmul_sumcheck(&mut tp, &w, wc, &x, &y, 1).unwrap();
        let pm = ms(t);
        let t = Instant::now();
        let mut tv = FourRussiansTranscript::new(b"bench");
        verify_matmul_sumcheck_transcript(&mut tv, &proof).unwrap();
        let vm = ms(t);
        println!(
            "LEGACY {name} T=1 4R+OuterLab71(Standard128): outerlab_commit_ms={commit_ms:.1} prove_ms={pm:.2} verify_ms={vm:.2} bytes={}",
            proof.proof_bytes()
        );
    }
}

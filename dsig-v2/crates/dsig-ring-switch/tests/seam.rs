//! Seam tests: Keccak-GKR boundary claims discharged by ring-switch openings, and the
//! dual-committed `C_p` / `C_bin` seam with its absorption order.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsParams};
use dsig_binfield::poly::{eq_table, mle_eval_bits};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, poly};
use dsig_keccak_gkr::{Boundary, State, Variant, boundary_words};
use dsig_ring_switch::{
    DualSeamProof, RingSwitchClaim, RingSwitchParams, SeamError, WitnessCommitment,
    bits_from_words, commit_bits, prove_dual_committed_seam, prove_ring_switch,
    verify_dual_committed_seam, verify_keccak_hvzk_via_ring_switch, verify_ring_switch,
};

const LOG_N: usize = 13;

fn words_of(bits: &[u8]) -> Vec<u64> {
    bits.chunks(64)
        .map(|c| c.iter().enumerate().fold(0u64, |acc, (b, &x)| acc | (u64::from(x) << b)))
        .collect()
}

fn prime_claim(bits: &[u8], rng: &mut SplitMix64) -> (Vec<Ext5>, Ext5) {
    let fp: Vec<Fp> = bits.iter().map(|&b| Fp::new(b as u64)).collect();
    let r_p: Vec<Ext5> = (0..bits.len().trailing_zeros()).map(|_| rng.ext5()).collect();
    let v_p = poly::mle_eval_base(&fp, &r_p);
    (r_p, v_p)
}

/// TurboSHAKE12 GKR over 4 states: the `Output` boundary table has `11 + 2 = 13` bit variables.
fn keccak_boundary() -> (Vec<u8>, Vec<u8>, Vec<dsig_keccak_gkr::BoundaryClaim>, BinTranscript) {
    let mut rng = SplitMix64::new(5);
    let inputs: Vec<State> = (0..4).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
    let (bs, gkr) =
        dsig_keccak_gkr::prove(Variant::TurboShake12, b"seam", &inputs, &mut BinTranscript::new(b"k"));
    let mut vt = BinTranscript::new(b"k");
    let claims = dsig_keccak_gkr::verify(Variant::TurboShake12, 4, b"seam", &gkr, &mut vt).unwrap();
    let out_bits = bits_from_words(&boundary_words(&bs.outputs));
    let in_bits = bits_from_words(&boundary_words(&inputs));
    (out_bits, in_bits, claims, vt)
}

#[test]
fn keccak_boundary_claim_discharged_by_ring_switch() {
    let (out_bits, in_bits, claims, vt) = keccak_boundary();
    assert_eq!(claims[0].table, Boundary::Output);
    assert_eq!(claims[1].table, Boundary::Input);
    let out = &claims[0];
    assert_eq!(out.point.len(), LOG_N);
    assert_eq!(mle_eval_bits(&words_of(&out_bits), &out.point), out.value);

    let params = RingSwitchParams::new(LOG_N).unwrap();
    let mut srng = SplitMix64::new(6);
    let mut rng = XofRng::from_seed([6; 32]);
    let open = |bits: &[u8], r_bin: &[BinExt], v_bin: BinExt, rng: &mut XofRng, srng: &mut SplitMix64| {
        let (r_p, v_p) = prime_claim(bits, srng);
        let claim = RingSwitchClaim { r_p, v_p, r_bin: r_bin.to_vec(), v_bin };
        let (comm, st) = commit_bits(&params, bits, rng).unwrap();
        let mut pt = vt.clone();
        let proof = prove_ring_switch(&params, &comm, st, &claim, rng, pt.inner_mut()).unwrap();
        (comm, claim, proof)
    };

    // Honest discharge of the `Output` claim.
    let (comm, claim, proof) = open(&out_bits, &out.point, out.value, &mut rng, &mut srng);
    assert_eq!(
        verify_keccak_hvzk_via_ring_switch(&params, &comm, Boundary::Output, out, &claim, &proof, &mut vt.clone()),
        Ok(())
    );

    // The `Input` claim is not on the table `comm` commits.
    assert_eq!(
        verify_keccak_hvzk_via_ring_switch(&params, &comm, Boundary::Output, &claims[1], &claim, &proof, &mut vt.clone()),
        Err(SeamError::BoundaryTable { expected: Boundary::Output, got: Boundary::Input })
    );

    // A valid ring-switch opening at a different point does not discharge the GKR claim.
    let mut moved = out.point.clone();
    moved[0] ^= BinExt::ONE;
    let v_moved = mle_eval_bits(&words_of(&out_bits), &moved);
    let (comm_m, claim_m, proof_m) = open(&out_bits, &moved, v_moved, &mut rng, &mut srng);
    assert_eq!(verify_ring_switch(&params, &comm_m, &claim_m, &proof_m, vt.clone().inner_mut()), Ok(()));
    assert_eq!(
        verify_keccak_hvzk_via_ring_switch(&params, &comm_m, Boundary::Output, out, &claim_m, &proof_m, &mut vt.clone()),
        Err(SeamError::PointMismatch)
    );

    // A valid ring-switch opening of a committed table that disagrees with the GKR value is rejected.
    let mut lied = out_bits.clone();
    lied[100] ^= 1;
    let v_lied = mle_eval_bits(&words_of(&lied), &out.point);
    assert_ne!(v_lied, out.value);
    let (comm_l, claim_l, proof_l) = open(&lied, &out.point, v_lied, &mut rng, &mut srng);
    assert_eq!(verify_ring_switch(&params, &comm_l, &claim_l, &proof_l, vt.clone().inner_mut()), Ok(()));
    assert_eq!(
        verify_keccak_hvzk_via_ring_switch(&params, &comm_l, Boundary::Output, out, &claim_l, &proof_l, &mut vt.clone()),
        Err(SeamError::ValueMismatch)
    );

    // Claiming the GKR value for the disagreeing table fails inside the ring-switch opening.
    let (comm_f, claim_f, proof_f) = open(&lied, &out.point, out.value, &mut rng, &mut srng);
    assert!(matches!(
        verify_keccak_hvzk_via_ring_switch(&params, &comm_f, Boundary::Output, out, &claim_f, &proof_f, &mut vt.clone()),
        Err(SeamError::RingSwitch(_))
    ));

    // The input table is discharged the same way.
    let inp = &claims[1];
    let (comm_i, claim_i, proof_i) = open(&in_bits, &inp.point, inp.value, &mut rng, &mut srng);
    assert_eq!(
        verify_keccak_hvzk_via_ring_switch(&params, &comm_i, Boundary::Input, inp, &claim_i, &proof_i, &mut vt.clone()),
        Ok(())
    );
}

fn random_bits(seed: u64) -> Vec<u8> {
    let mut rng = SplitMix64::new(seed);
    (0..1usize << LOG_N).map(|_| (rng.next_u64() & 1) as u8).collect()
}

#[test]
fn dual_committed_seam_honest_and_disagreeing() {
    let params = RingSwitchParams::new(LOG_N).unwrap();
    let bp = BinPcsParams::qrom_128(LOG_N).unwrap();
    let a = random_bits(71);
    let mut srng = SplitMix64::new(72);
    let (r_p, v_p) = prime_claim(&a, &mut srng);
    let mut rng = XofRng::from_seed([73; 32]);

    // Honest, with `C_bin`.
    let (c_p, st) = commit_bits(&params, &a, &mut rng).unwrap();
    let (c_bin, bst) = pcs::commit(&bp, &words_of(&a));
    let (r_seam, proof) =
        prove_dual_committed_seam(&params, &c_p, st, Some((&bp, &bst)), &r_p, v_p, &mut rng, &mut BinTranscript::new(b"s"))
            .unwrap();
    assert_eq!(proof.v_bin, mle_eval_bits(&words_of(&a), &r_seam));
    assert_eq!(
        verify_dual_committed_seam(&params, &c_p, Some((&bp, &c_bin)), &r_p, v_p, &proof, &mut BinTranscript::new(b"s")),
        Ok(r_seam)
    );
    // Dropping `C_bin` from the statement, or the opening from the proof, is rejected.
    assert!(verify_dual_committed_seam(&params, &c_p, None, &r_p, v_p, &proof, &mut BinTranscript::new(b"s")).is_err());
    let stripped = DualSeamProof { bin_opening: None, ..proof.clone() };
    assert_eq!(
        verify_dual_committed_seam(&params, &c_p, Some((&bp, &c_bin)), &r_p, v_p, &stripped, &mut BinTranscript::new(b"s")),
        Err(SeamError::Shape)
    );

    // Honest, without `C_bin`.
    let (c_p2, st2) = commit_bits(&params, &a, &mut rng).unwrap();
    let (r2, proof2) =
        prove_dual_committed_seam(&params, &c_p2, st2, None, &r_p, v_p, &mut rng, &mut BinTranscript::new(b"s")).unwrap();
    assert_eq!(
        verify_dual_committed_seam(&params, &c_p2, None, &r_p, v_p, &proof2, &mut BinTranscript::new(b"s")),
        Ok(r2)
    );

    // `C_bin` commits a different bit-vector than `C_p`: the openings disagree at `r_seam`.
    let mut b = a.clone();
    b[4321] ^= 1;
    let (c_p3, st3) = commit_bits(&params, &a, &mut rng).unwrap();
    let (c_bin_b, bst_b) = pcs::commit(&bp, &words_of(&b));
    let (_, proof3) =
        prove_dual_committed_seam(&params, &c_p3, st3, Some((&bp, &bst_b)), &r_p, v_p, &mut rng, &mut BinTranscript::new(b"s"))
            .unwrap();
    assert!(matches!(
        verify_dual_committed_seam(&params, &c_p3, Some((&bp, &c_bin_b)), &r_p, v_p, &proof3, &mut BinTranscript::new(b"s")),
        Err(SeamError::BinPcs(_))
    ));
}

/// A nonempty `S subset 0..2^LOG_N` with `XOR_{i in S} eq(r, i) = 0` in `GF(2^320)`: the first 321
/// vectors `eq(r, i)` are linearly dependent over `GF(2)`, found by Gaussian elimination.
fn eq_kernel_vector(r: &[BinExt]) -> Vec<usize> {
    let eq = eq_table(r);
    let to_bits = |e: &BinExt| e.0.map(|w| w.0);
    let mut basis: Vec<([u64; 5], Vec<usize>)> = Vec::new();
    for (i, e) in eq.iter().enumerate().take(321) {
        let mut v = to_bits(e);
        let mut combo = vec![i];
        for (bv, bc) in &basis {
            let pivot = (0..320).find(|&k| (bv[k / 64] >> (k % 64)) & 1 == 1).unwrap();
            if (v[pivot / 64] >> (pivot % 64)) & 1 == 1 {
                for k in 0..5 {
                    v[k] ^= bv[k];
                }
                for &c in bc {
                    if let Some(p) = combo.iter().position(|&x| x == c) {
                        combo.swap_remove(p);
                    } else {
                        combo.push(c);
                    }
                }
            }
        }
        if v == [0; 5] {
            return combo;
        }
        // Keep the basis in reduced form so each pivot appears in exactly one basis vector.
        let pivot = (0..320).find(|&k| (v[k / 64] >> (k % 64)) & 1 == 1).unwrap();
        for (bv, bc) in basis.iter_mut() {
            if (bv[pivot / 64] >> (pivot % 64)) & 1 == 1 {
                for k in 0..5 {
                    bv[k] ^= v[k];
                }
                for &c in &combo {
                    if let Some(p) = bc.iter().position(|&x| x == c) {
                        bc.swap_remove(p);
                    } else {
                        bc.push(c);
                    }
                }
            }
        }
        basis.push((v, combo));
    }
    unreachable!("321 vectors in GF(2)^320 are dependent")
}

/// The seam transcript with `r_seam` squeezed BEFORE `C_bin` is absorbed (same labels as
/// `dsig_ring_switch::seam`). Used only to show that the forgery below is real against that order.
fn absorb_wrong_order(c_p: &WitnessCommitment, bp: &BinPcsParams, cb: &BinCommitment, t: &mut BinTranscript) -> Vec<BinExt> {
    t.absorb(b"dsig-rs-seam/c-p", &c_p.0.to_bytes());
    let r = t.challenge_exts(LOG_N);
    t.absorb(b"dsig-rs-seam/c-bin", &[1]);
    t.absorb(b"dsig-rs-seam/c-bin", &bp.descriptor());
    t.absorb_digest(b"dsig-rs-seam/c-bin", &cb.root);
    r
}

#[test]
fn dual_seam_rejects_c_bin_chosen_after_r_seam() {
    let params = RingSwitchParams::new(LOG_N).unwrap();
    let bp = BinPcsParams::qrom_128(LOG_N).unwrap();
    let a = random_bits(81);
    let mut srng = SplitMix64::new(82);
    let (r_p, v_p) = prime_claim(&a, &mut srng);
    let mut rng = XofRng::from_seed([83; 32]);
    let (c_p, st) = commit_bits(&params, &a, &mut rng).unwrap();

    // The forger learns `r` from a transcript that has absorbed only `C_p`, then picks `B != A` with
    // `B~(r) = A~(r)` and commits `C_bin = Com(B)`.
    let mut probe = BinTranscript::new(b"s");
    probe.absorb(b"dsig-rs-seam/c-p", &c_p.0.to_bytes());
    let r = probe.challenge_exts(LOG_N);
    let kernel = eq_kernel_vector(&r);
    assert!(!kernel.is_empty());
    let mut b = a.clone();
    for &i in &kernel {
        b[i] ^= 1;
    }
    assert_ne!(a, b);
    let v_a = mle_eval_bits(&words_of(&a), &r);
    assert_eq!(mle_eval_bits(&words_of(&b), &r), v_a);
    let (c_bin_b, bst_b) = pcs::commit(&bp, &words_of(&b));

    // Forged proof under the wrong order: ring-switch opens `A` and the binary PCS opens `B`, both at `r`.
    let mut ft = BinTranscript::new(b"s");
    let r_f = absorb_wrong_order(&c_p, &bp, &c_bin_b, &mut ft);
    assert_eq!(r_f, r);
    ft.absorb_ext(b"dsig-rs-seam/v-bin", &[v_a]);
    let claim = RingSwitchClaim { r_p: r_p.clone(), v_p, r_bin: r.clone(), v_bin: v_a };
    let rs_proof = prove_ring_switch(&params, &c_p, st, &claim, &mut rng, ft.inner_mut()).unwrap();
    let bin_proof = pcs::open(&bp, &bst_b, &[(r.clone(), v_a)], &mut ft).unwrap();
    let forged = DualSeamProof { v_bin: v_a, ring_switch: rs_proof, bin_opening: Some(bin_proof) };

    // Against the wrong order both openings verify, so `C_p = Com(A)` and `C_bin = Com(B)` would be
    // accepted as one bit-vector.
    let mut wt = BinTranscript::new(b"s");
    let r_w = absorb_wrong_order(&c_p, &bp, &c_bin_b, &mut wt);
    wt.absorb_ext(b"dsig-rs-seam/v-bin", &[forged.v_bin]);
    let claim_w = RingSwitchClaim { r_p: r_p.clone(), v_p, r_bin: r_w.clone(), v_bin: forged.v_bin };
    assert_eq!(verify_ring_switch(&params, &c_p, &claim_w, &forged.ring_switch, wt.inner_mut()), Ok(()));
    assert_eq!(pcs::verify(&bp, &c_bin_b, &[(r_w, forged.v_bin)], forged.bin_opening.as_ref().unwrap(), &mut wt), Ok(()));

    // The seam verifier absorbs `C_bin` before squeezing, so `r_seam != r` and the forgery fails.
    let got = verify_dual_committed_seam(&params, &c_p, Some((&bp, &c_bin_b)), &r_p, v_p, &forged, &mut BinTranscript::new(b"s"));
    assert!(matches!(got, Err(SeamError::RingSwitch(_))), "{got:?}");
}

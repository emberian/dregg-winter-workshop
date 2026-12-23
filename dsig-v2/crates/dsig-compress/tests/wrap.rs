//! The wrapped `Keccak-GKR` end to end on a small table, and the mutations it must reject.

use std::sync::Arc;

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_compress::{
    BinClaim, BridgeError, WrapError, WrapParams, WrappedProof, prove_wrapped, verify_wrapped,
};
use dsig_field::Ext5;
use dsig_field::keccak::{State, keccak_f};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{GkrProof, Variant, stacked_boundary_words};
use dsig_lattice_pcs::fold_rel::BridgeMaskClaim;
use dsig_lattice_pcs::outer_lab::{TCommitMsg, pack_l2_witness, unpack_l2_witness};
use dsig_lattice_pcs::params::{BRIDGE_MASK_MAX, ColumnKind};
use dsig_lattice_pcs::ring71::{DEG71, Ring71Coeff, SecurityTier};
use dsig_lattice_pcs::jl::{TailError, ceil_sqrt};
use dsig_lattice_pcs::verifier::OuterLab71VerifyError;

const INSTANCES: usize = 8;

fn inputs(seed: u64) -> Vec<State> {
    let mut x = seed | 1;
    (0..INSTANCES)
        .map(|_| {
            core::array::from_fn(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x
            })
        })
        .collect()
}

fn no_extra(_: &mut BinTranscript) -> Result<Vec<BinClaim>, WrapError> {
    Ok(Vec::new())
}

fn prove(params: &WrapParams, inputs: &[State]) -> WrappedProof {
    let mut t = BinTranscript::new(b"wrap-test");
    let (outputs, proof, ()) =
        prove_wrapped(params, Variant::Keccak24, inputs, &mut t, |_, _, _| Ok::<_, WrapError>((Vec::new(), ()))).unwrap();
    for (i, o) in inputs.iter().zip(&outputs) {
        let mut s = *i;
        keccak_f(&mut s);
        assert_eq!(s, *o);
    }
    proof
}

fn verify(params: &WrapParams, proof: &WrappedProof) -> Result<(), WrapError> {
    verify_wrapped(params, Variant::Keccak24, proof, &mut BinTranscript::new(b"wrap-test"), no_extra)
}

#[test]
fn honest_wrap_verifies_round_trips_and_caches_crs() {
    let params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let params_again = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    assert!(Arc::ptr_eq(&params.outerlab, &params_again.outerlab), "CRS must be cached in OnceLock");
    assert_eq!(params.bit_vars, 15);
    let ins = inputs(1);
    let proof = prove(&params, &ins);
    verify(&params, &proof).unwrap();

    // Fresh OS CSPRNG blinders & bridge masks randomize both `root` and `bridge.counts` across runs!
    let proof_b = prove(&params, &ins);
    verify(&params, &proof_b).unwrap();
    assert_ne!(proof.root, proof_b.root, "blinder seeds must be freshly random, not [0u8; 32]");
    assert_ne!(proof.bridge.counts, proof_b.bridge.counts, "bridge parity counts must be freshly blinded");

    let bytes = proof.to_bytes(&params);
    let sizes = proof.bytes(&params);
    assert_eq!(bytes.len(), sizes.total());
    assert_eq!(sizes.gkr, GkrProof::encoded_len(Variant::Keccak24, INSTANCES));
    let back = WrappedProof::from_bytes(&params, sizes.gkr, &bytes).unwrap();
    assert_eq!(back, proof);
    verify(&params, &back).unwrap();
    assert!(WrappedProof::from_bytes(&params, sizes.gkr, &bytes[..bytes.len() - 1]).is_none());

    // Another split of the bridge is another proof system: the proof does not transfer.
    let other = WrapParams::for_variant_with_tier(Variant::Keccak24, INSTANCES, 0, SecurityTier::Everyday80).unwrap();
    assert!(verify(&other, &proof).is_err());
    let proof2 = prove(&other, &ins);
    verify(&other, &proof2).unwrap();
    assert!(proof2.bytes(&other).bridge < sizes.bridge);
}

#[test]
fn extra_claims_are_discharged_by_the_same_opening() {
    let params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let ins = inputs(2);
    let run = |lie: bool| {
        let mut t = BinTranscript::new(b"wrap-test");
        prove_wrapped(&params, Variant::Keccak24, &ins, &mut t, |t, words, _| {
            let z = t.challenge_exts(params.bit_vars);
            let mut v = mle_eval_bits(words, &z);
            if lie {
                v ^= BinExt::ONE;
            }
            t.absorb_ext(b"extra", &[v]);
            Ok::<_, WrapError>((vec![(z, v)], v))
        })
        .unwrap()
    };
    let check = |proof: &WrappedProof, v: BinExt| {
        verify_wrapped(&params, Variant::Keccak24, proof, &mut BinTranscript::new(b"wrap-test"), |t| {
            let z = t.challenge_exts(params.bit_vars);
            t.absorb_ext(b"extra", &[v]);
            Ok::<_, WrapError>(vec![(z, v)])
        })
    };
    let (_, proof, v) = run(false);
    check(&proof, v).unwrap();
    assert!(check(&proof, v ^ BinExt::ONE).is_err());
    let (_, forged, lie) = run(true);
    assert!(matches!(check(&forged, lie), Err(WrapError::Batch(_))));
}

#[test]
fn regression_an_extra_claim_that_is_not_opened_would_let_a_lie_through() {
    let params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let ins = inputs(8);
    let run = |hand_over: bool| {
        let mut t = BinTranscript::new(b"wrap-test");
        prove_wrapped(&params, Variant::Keccak24, &ins, &mut t, |t, words, _| {
            let z = t.challenge_exts(params.bit_vars);
            let lie = mle_eval_bits(words, &z) ^ BinExt::ONE;
            t.absorb_ext(b"extra", &[lie]);
            Ok::<_, WrapError>((if hand_over { vec![(z, lie)] } else { Vec::new() }, lie))
        })
        .unwrap()
    };
    let check = |proof: &WrappedProof, lie: BinExt, hand_over: bool| {
        verify_wrapped(&params, Variant::Keccak24, proof, &mut BinTranscript::new(b"wrap-test"), |t| {
            let z = t.challenge_exts(params.bit_vars);
            t.absorb_ext(b"extra", &[lie]);
            Ok::<_, WrapError>(if hand_over { vec![(z, lie)] } else { Vec::new() })
        })
    };
    let (_, unopened, lie) = run(false);
    assert_eq!(check(&unopened, lie, false), Ok(()));
    let (_, opened, lie) = run(true);
    assert!(matches!(check(&opened, lie, true), Err(WrapError::Batch(_))));
    assert!(check(&unopened, lie, true).is_err());
    assert!(check(&opened, lie, false).is_err());
}

#[test]
fn regression_forged_inner_proofs_are_rejected() {
    let params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let ins = inputs(3);
    let proof = prove(&params, &ins);
    let bytes = proof.to_bytes(&params);
    let sizes = proof.bytes(&params);

    let gkr = sizes.root..sizes.root + sizes.gkr;
    let batch = gkr.end..gkr.end + sizes.batch;
    let bridge = batch.end..batch.end + sizes.bridge;
    for region in [&gkr, &batch, &bridge] {
        for at in [region.start, region.start + region.len() / 2, region.end - 1] {
            let mut bad = bytes.clone();
            bad[at] ^= 1;
            if let Some(p) = WrappedProof::from_bytes(&params, sizes.gkr, &bad) {
                assert!(verify(&params, &p).is_err(), "flipped byte {at} accepted");
            }
        }
    }

    let other = prove(&params, &inputs(4));
    let mut spliced = other.clone();
    spliced.root = proof.root.clone();
    assert!(verify(&params, &spliced).is_err());
    let mut spliced = proof.clone();
    spliced.gkr = other.gkr.clone();
    assert!(verify(&params, &spliced).is_err());
}

#[test]
fn regression_a_committed_table_that_is_not_the_permutation_table_is_rejected() {
    use dsig_compress::{prove_claim_batch, prove_bridge_with_masks, sample_bridge_masks};
    use dsig_lattice_pcs::commit::commit_bits_packed_with_mask;

    let params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let ins = inputs(7);
    let outs: Vec<State> = ins
        .iter()
        .map(|s| {
            let mut s = *s;
            keccak_f(&mut s);
            s
        })
        .collect();
    let mut table = stacked_boundary_words(&ins, &outs);
    assert_eq!(table.len() * 64, 1 << params.bit_vars);
    let last = table.len() - 40;
    table[last] ^= 1 << 9;

    let mut rng = XofRng::from_seed([0x42; 32]);
    let masks = sample_bridge_masks(params.bridge_l2(), &mut rng);
    let state = commit_bits_packed_with_mask(&params.outerlab, &table, masks, [0x11; 32]);
    let root_bytes = state.root().to_wire_bytes();
    let mut t = BinTranscript::new(b"wrap-test");
    t.absorb_header(b"dsig-compress/params", &params.descriptor());
    let mut replay = t.clone();
    let (_, gkr) = dsig_keccak_gkr::prove(Variant::Keccak24, &root_bytes, &ins, &mut t);
    let claims = dsig_keccak_gkr::verify(Variant::Keccak24, INSTANCES, &root_bytes, &gkr, &mut replay).unwrap();
    let (mut out_pt, mut in_pt) = (claims[0].point.clone(), claims[1].point.clone());
    out_pt.push(BinExt::ONE);
    in_pt.push(BinExt::ZERO);
    let claims: Vec<BinClaim> = vec![(out_pt, claims[0].value), (in_pt, claims[1].value)];
    assert_ne!(mle_eval_bits(&table, &claims[0].0), claims[0].1);
    assert_eq!(mle_eval_bits(&table, &claims[1].0), claims[1].1);

    let (batch, point) = prove_claim_batch(&table, &claims, &mut t).unwrap();
    let (root, _, opening, bridge) = state
        .open_once(
            &params.outerlab,
            &mut t,
            |mask_raw, tr| {
                let (bridge, form) = prove_bridge_with_masks(&table, &point, params.bridge_l1, mask_raw, tr)?;
                let eta_powers = form.eta_powers.clone();
                let mask_eval = form.mask_eval;
                Ok::<_, BridgeError>((form, eta_powers, mask_eval, bridge))
            },
            |tr| tr,
        )
        .unwrap();
    let forged = WrappedProof { root, gkr, batch, bridge, opening };
    assert!(matches!(verify(&params, &forged), Err(WrapError::Batch(_))));
}

#[test]
fn regression_tampered_outer_witness_and_blinded_bridge_are_rejected() {
    let params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let proof = prove(&params, &inputs(5));
    let (plan, _) = params.outerlab.lab_for(ColumnKind::Bit);
    let last = plan.rounds.last().unwrap();
    let count = last.bw * DEG71;
    let z = unpack_l2_witness(&proof.opening.outer_lab.final_witness, count).unwrap();

    // One coefficient of the final witness changed by one inside the l_2 bound.
    let mut bumped = z.clone();
    let pos = count / 2;
    bumped[pos] += if bumped[pos] < 0 { 1 } else { -1 };
    let mut bad = proof.clone();
    bad.opening.outer_lab.final_witness = pack_l2_witness(&bumped).unwrap();
    assert!(matches!(
        verify(&params, &bad),
        Err(WrapError::Opening(OuterLab71VerifyError::Tail(
            TailError::LinearLane | TailError::AjtaiCommitment | TailError::FinalL2Bound | TailError::Shape
        )))
    ));

    // Tampered outer commitment, u_v, and root.
    let mut bad = proof.clone();
    match &mut bad.opening.outer_lab.rounds[0].t_msg {
        TCommitMsg::Outer(c) => c[0] = c[0].add(&Ring71Coeff::one()),
        TCommitMsg::Direct(cs) => cs[0][0] = cs[0][0].add(&Ring71Coeff::one()),
    }
    assert!(verify(&params, &bad).is_err());

    let mut bad = proof.clone();
    bad.opening.u_v[0] = bad.opening.u_v[0].add(&Ring71Coeff::one());
    assert!(verify(&params, &bad).is_err());

    let mut bad = proof.clone();
    bad.root.0[0] = bad.root.0[0].add(&Ring71Coeff::one());
    assert!(verify(&params, &bad).is_err());

    // Tampered blinded bridge counts: even change preserves parity and fails sumcheck;
    // odd change fails parity directly; forged mask_eval fails opening!
    let max_c = (1i64 << params.bridge_l1) + 2 * BRIDGE_MASK_MAX;
    let mut bad = proof.clone();
    let slot = bad.bridge.counts.iter().position(|&c| c + 2 <= max_c).unwrap();
    bad.bridge.counts[slot] += 2;
    assert!(matches!(
        verify(&params, &bad),
        Err(WrapError::Opening(OuterLab71VerifyError::SumcheckFinalMismatch))
    ));
    let mut bad = proof.clone();
    bad.bridge.counts[slot] += 1;
    assert_eq!(verify(&params, &bad), Err(WrapError::Bridge(BridgeError::Parity)));

    let mut bad = proof.clone();
    bad.bridge.mask_eval += Ext5::ONE;
    assert!(matches!(verify(&params, &bad), Err(WrapError::Opening(_))));
}

#[test]
fn regression_norm_bound_violation_is_rejected() {
    let params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let proof = prove(&params, &inputs(6));
    let (plan, _) = params.outerlab.lab_for(ColumnKind::Bit);
    let last = plan.rounds.last().unwrap();
    let count = last.bw * DEG71;
    let mut z = unpack_l2_witness(&proof.opening.outer_lab.final_witness, count).unwrap();
    z[0] = ceil_sqrt(last.out_bound_sq) as i64 + 1;
    let mut bad = proof.clone();
    bad.opening.outer_lab.final_witness = pack_l2_witness(&z).unwrap();
    assert_eq!(
        verify(&params, &bad),
        Err(WrapError::Opening(OuterLab71VerifyError::Tail(TailError::FinalL2Bound)))
    );
}

fn prove_v(params: &WrapParams, inputs: &[State]) -> WrappedProof {
    let mut t = BinTranscript::new(b"wrap-test");
    prove_wrapped(params, params.variant, inputs, &mut t, |_, _, _| Ok::<_, WrapError>((Vec::new(), ()))).unwrap().1
}

fn verify_v(params: &WrapParams, proof: &WrappedProof) -> Result<(), WrapError> {
    verify_wrapped(params, params.variant, proof, &mut BinTranscript::new(b"wrap-test"), no_extra)
}

#[test]
fn checkpointed_wrap_verifies_with_half_the_gkr() {
    let full = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let half = WrapParams::checkpointed_with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    assert_eq!((half.io_vars, half.bit_vars), (full.bit_vars, full.bit_vars + 1));
    let ins = inputs(9);
    let proof = prove_v(&half, &ins);
    verify_v(&half, &proof).unwrap();
    let sizes = proof.bytes(&half);
    assert_eq!(sizes.gkr, GkrProof::encoded_len(Variant::Keccak24Checkpointed, INSTANCES));
    assert!(100 * sizes.gkr < 53 * GkrProof::encoded_len(Variant::Keccak24, INSTANCES), "{} bytes", sizes.gkr);
    let bytes = proof.to_bytes(&half);
    assert_eq!(bytes.len(), sizes.total());
    let back = WrappedProof::from_bytes(&half, sizes.gkr, &bytes).unwrap();
    assert_eq!(back, proof);
    verify_v(&half, &back).unwrap();

    assert!(verify_v(&full, &proof).is_err());
    assert!(verify_v(&half, &prove_v(&full, &ins)).is_err());
    assert_eq!(
        verify_wrapped(&half, Variant::Keccak24, &proof, &mut BinTranscript::new(b"wrap-test"), no_extra),
        Err(WrapError::Shape)
    );
    assert!(WrapParams::for_variant_with_tier(Variant::TurboShake12, INSTANCES, 1, SecurityTier::Everyday80).is_some());

    let mut forged = WrapParams::checkpointed_with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    forged.bit_vars = forged.io_vars;
    assert_eq!(forged.check(), Err(WrapError::Shape));
    assert_eq!(verify_v(&forged, &proof), Err(WrapError::Shape));
    let mut t = BinTranscript::new(b"wrap-test");
    assert!(matches!(
        prove_wrapped(&forged, forged.variant, &ins, &mut t, |_, _, _| Ok::<_, WrapError>((Vec::new(), ()))),
        Err(WrapError::Shape)
    ));
    let mut forged = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    forged.variant = Variant::Keccak24Checkpointed;
    assert_eq!(forged.check(), Err(WrapError::Shape));
}

#[test]
fn regression_a_wrong_midpoint_is_rejected() {
    use dsig_compress::{prove_claim_batch, prove_bridge_with_masks, sample_bridge_masks, verify_claim_batch, verify_bridge};
    use dsig_lattice_pcs::commit::commit_bits_packed_with_mask;
    use dsig_lattice_pcs::verifier::verify_open_linear_with_mask;

    let params = WrapParams::checkpointed_with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let ins = inputs(10);
    let outs: Vec<State> = ins
        .iter()
        .map(|s| {
            let mut s = *s;
            keccak_f(&mut s);
            s
        })
        .collect();
    let mut table = stacked_boundary_words(&ins, &outs);
    let io = table.len();
    let mids: Vec<State> = ins
        .iter()
        .map(|s| {
            let mut s = *s;
            for &rc in &dsig_field::keccak::RC[..12] {
                dsig_field::keccak::round(&mut s, rc);
            }
            s
        })
        .collect();
    table.extend(dsig_keccak_gkr::boundary_words(&mids));
    table.resize(2 * io, 0);
    table[io + 3] ^= 1 << 5;

    let mut rng = XofRng::from_seed([0x77; 32]);
    let masks = sample_bridge_masks(params.bridge_l2(), &mut rng);
    let state = commit_bits_packed_with_mask(&params.outerlab, &table, masks, [0x22; 32]);
    let root_bytes = state.root().to_wire_bytes();
    let mut t = BinTranscript::new(b"wrap-test");
    t.absorb_header(b"dsig-compress/params", &params.descriptor());
    let mut replay = t.clone();
    let (_, gkr) = dsig_keccak_gkr::prove(params.variant, &root_bytes, &ins, &mut t);
    let claims = dsig_keccak_gkr::verify(params.variant, INSTANCES, &root_bytes, &gkr, &mut replay).unwrap();
    let lifted: Vec<BinClaim> = claims
        .iter()
        .map(|c| {
            let mut z = c.point.clone();
            let (a, b) = match c.table {
                dsig_keccak_gkr::Boundary::Input => (BinExt::ZERO, BinExt::ZERO),
                dsig_keccak_gkr::Boundary::Output => (BinExt::ONE, BinExt::ZERO),
                dsig_keccak_gkr::Boundary::Midpoint => (BinExt::ZERO, BinExt::ONE),
            };
            z.push(a);
            z.push(b);
            (z, c.value)
        })
        .collect();
    let wrong: Vec<bool> = lifted.iter().map(|(z, v)| mle_eval_bits(&table, z) != *v).collect();
    assert!(wrong.iter().any(|&w| w));
    assert!(!wrong[0] && !wrong[3]);

    let (batch, point) = prove_claim_batch(&table, &lifted, &mut t).unwrap();
    let (root, _, opening, bridge) = state
        .open_once(
            &params.outerlab,
            &mut t,
            |mask_raw, tr| {
                let (bridge, form) = prove_bridge_with_masks(&table, &point, params.bridge_l1, mask_raw, tr)?;
                let eta_powers = form.eta_powers.clone();
                let mask_eval = form.mask_eval;
                Ok::<_, BridgeError>((form, eta_powers, mask_eval, bridge))
            },
            |tr| tr,
        )
        .unwrap();
    let forged = WrappedProof { root, gkr, batch, bridge, opening };
    assert!(matches!(verify_v(&params, &forged), Err(WrapError::Batch(_))));

    // Ablation: dropping the midpoint claims accepts the tampered table (with a fresh one-time mask commitment).
    let io_only: Vec<BinClaim> = vec![lifted[0].clone(), lifted[3].clone()];
    let masks2 = sample_bridge_masks(params.bridge_l2(), &mut rng);
    let state2 = commit_bits_packed_with_mask(&params.outerlab, &table, masks2, [0x23; 32]);
    let mut pt = BinTranscript::new(b"wrap-test/ablation");
    let (batch, point) = prove_claim_batch(&table, &io_only, &mut pt).unwrap();
    let (root2, _, opening, bridge) = state2
        .open_once(
            &params.outerlab,
            &mut pt,
            |mask_raw, tr| {
                let (bridge, form) = prove_bridge_with_masks(&table, &point, params.bridge_l1, mask_raw, tr)?;
                let eta_powers = form.eta_powers.clone();
                let mask_eval = form.mask_eval;
                Ok::<_, BridgeError>((form, eta_powers, mask_eval, bridge))
            },
            |tr| tr,
        )
        .unwrap();
    let mut vt = BinTranscript::new(b"wrap-test/ablation");
    let (vpoint, vvalue) = verify_claim_batch(&io_only, &batch, &mut vt).unwrap();
    let vform = verify_bridge(&vpoint, vvalue, params.bridge_l1, &bridge, &mut vt).unwrap();
    let vmc = BridgeMaskClaim { eta_powers: &vform.eta_powers, mask_eval: vform.mask_eval };
    verify_open_linear_with_mask(
        &params.outerlab,
        &root2,
        &vform,
        vform.value,
        ColumnKind::Bit,
        None,
        Some(vmc),
        &opening,
        &mut vt,
    )
    .unwrap();
}


#[test]
fn turboshake12_wrap_verifies_round_trips_and_rejects_cross_variant_and_tamper() {
    let ts_params = WrapParams::turboshake12_with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let k24_params = WrapParams::with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    let ck_params = WrapParams::checkpointed_with_tier(INSTANCES, SecurityTier::Everyday80).unwrap();
    assert_eq!(ts_params.io_vars, k24_params.io_vars);
    assert_eq!(ts_params.bit_vars, k24_params.io_vars);
    assert_eq!(ts_params.variant, Variant::TurboShake12);
    assert_ne!(ts_params.descriptor(), ck_params.descriptor());
    assert_ne!(ts_params.descriptor(), k24_params.descriptor());

    let ins = inputs(17);
    let mut t = BinTranscript::new(b"ts12-wrap-test");
    let (outputs, proof, ()) = prove_wrapped(&ts_params, Variant::TurboShake12, &ins, &mut t, |_, _, _| {
        Ok::<_, WrapError>((Vec::new(), ()))
    })
    .unwrap();
    for (i, o) in ins.iter().zip(&outputs) {
        let mut s = *i;
        for &rc in &dsig_field::keccak::RC[12..24] {
            dsig_field::keccak::round(&mut s, rc);
        }
        assert_eq!(s, *o);
    }

    verify_wrapped(&ts_params, Variant::TurboShake12, &proof, &mut BinTranscript::new(b"ts12-wrap-test"), no_extra)
        .unwrap();

    let sizes = proof.bytes(&ts_params);
    assert_eq!(sizes.gkr, GkrProof::encoded_len(Variant::TurboShake12, INSTANCES));
    assert!(sizes.gkr < GkrProof::encoded_len(Variant::Keccak24, INSTANCES));
    let bytes = proof.to_bytes(&ts_params);
    assert_eq!(bytes.len(), sizes.total());
    let back = WrappedProof::from_bytes(&ts_params, sizes.gkr, &bytes).unwrap();
    assert_eq!(back, proof);
    verify_wrapped(&ts_params, Variant::TurboShake12, &back, &mut BinTranscript::new(b"ts12-wrap-test"), no_extra)
        .unwrap();

    // Cross-variant & parameter tamper rejection.
    assert_eq!(
        verify_wrapped(&ts_params, Variant::Keccak24, &proof, &mut BinTranscript::new(b"ts12-wrap-test"), no_extra),
        Err(WrapError::Shape)
    );
    assert!(
        verify_wrapped(&k24_params, Variant::Keccak24, &proof, &mut BinTranscript::new(b"ts12-wrap-test"), no_extra)
            .is_err()
    );
    let mut bad = proof.clone();
    bad.root.0[0] = bad.root.0[0].add(&Ring71Coeff::one());
    assert!(
        verify_wrapped(&ts_params, Variant::TurboShake12, &bad, &mut BinTranscript::new(b"ts12-wrap-test"), no_extra)
            .is_err()
    );
}

#[test]
fn spine_outerlab_multi_coprocessor_simd_lookup_channel_compresses_opening() {
    use dsig_compress::{
        SLAB_OUTERLAB_MAGIC, SlabOuterLabParams, SlabOuterLabProof, SlabOuterLabProver, SlabOuterLabVerifier,
        bind_slab_outerlab, commit_slab_outerlab, prove_slab_outerlab, verify_slab_outerlab,
    };
    use dsig_slab::channel::{ChannelCo, ChannelPort};
    use dsig_slab::layout::Layout;
    use dsig_slab::pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo};
    use dsig_slab::slab::{Bits, CoProver, CoVerifier};
    use dsig_slab::word_ops::{ShiftOp, SimdWordAndCo, WordLin, WordSystem};

    // 1. WordSystem of 6 words per lane (word_vars = 3), `2^lane_vars` lanes:
    //    w0 = en (0/1), w1 = a, w2 = b, w3 = a & rotl64(b, 7), w4 = (w3 ^ (a >> 3)) & (b ^ 0x55..55), w5 = tag
    let mut sys = WordSystem::new(6);
    sys.push_lin(
        &WordLin::word(1),
        &WordLin::shifted(2, ShiftOp::Rotr64(7)),
        &WordLin::word(3),
    );
    sys.push_lin(
        &WordLin::word(3).xor_with(&WordLin::shifted(1, ShiftOp::Srl(3))),
        &WordLin::word(2).xor_with(&WordLin::from_const(0x5555_5555_5555_5555)),
        &WordLin::word(4),
    );
    // 512 lanes, a 2^20-bit table. OuterLab71's opening barely grows with the table and BinPcs's
    // does, so whether OuterLab71 compresses is a property of the size. Measured with the plan-table
    // openings (2026-12-11): at 2^18 bits (128 lanes) OuterLab71 51,624 B against BinPcs Qrom128
    // 65,344 B (1.27x); at 2^20 (512 lanes) 62,838 B against 140,558 B (2.24x); at 2^21 OuterLab71 is
    // 67,273 B, over the 64 KiB bound below.
    // Since the affine fold (2026-12-11, 144f3c50) BinPcs Qrom128 at 2^20 is 100,574 B (1.60x), so
    // the assertion below is that OuterLab71 is the smaller one, not a fixed ratio.
    let lane_vars = 9usize;
    let n_lanes = 1usize << lane_vars;
    let simd_vars = SimdWordAndCo::segment_vars(&sys, lane_vars);

    // 2. An indexed PointerLinkCo: 16-entry write-once 64-bit arena, 16 reads, one per lane of a
    //    host of 4-word lanes (`en`, address, value), their pointers in `ptrs`.
    let log_k = 4usize;
    let log_n = 4usize;
    let read_stride_vars = 8usize;

    // 3. Receive segment for ChannelCo (one 8-word row per lane) + inactive segment.
    let recv_vars = simd_vars;

    let layout = Layout::new(&[
        ("simd", simd_vars),
        ("arena", log_k + 6),
        ("reads", log_n + read_stride_vars),
        ("ptrs", log_n + 6),
        ("recv", recv_vars),
        ("idle", 6),
    ])
    .unwrap();
    let simd_co = SimdWordAndCo::new(&layout, "simd", &sys, lane_vars).unwrap();
    let read_host = LinkHost {
        seg: layout.id("reads").unwrap(),
        lane_vars: log_n,
        stride_vars: read_stride_vars,
        ptr_seg: layout.id("ptrs").unwrap(),
        ports: vec![LinkPort::indexed(0, 1, 2)],
    };
    let lookup_co = PointerLinkCo::new(&layout, LinkTarget::words(layout.id("arena").unwrap(), log_k), vec![read_host]).unwrap();
    let emit_port = ChannelPort::from_word_layout(layout.id("simd").unwrap(), n_lanes, 3, 0, 0, &[1, 3, 4]).unwrap();
    let recv_port = ChannelPort::from_word_layout(layout.id("recv").unwrap(), n_lanes, 3, 0, 0, &[1, 3, 4]).unwrap();
    let idle_port = ChannelPort::inactive(layout.id("idle").unwrap());
    let chan_co = ChannelCo::new(vec![emit_port, idle_port], vec![recv_port]).unwrap();

    // Populate witness table.
    let mut table = vec![0u64; layout.words()];
    let mut lanes = Vec::with_capacity(n_lanes);
    for l in 0..n_lanes {
        let en = u64::from(l % 3 != 0);
        let a = 0x1020_3040_5060_7080u64.wrapping_mul(l as u64 + 1).wrapping_add(0x9e37_79b9_7f4a_7c15);
        let b = 0xfedc_ba98_7654_3210u64.wrapping_mul(l as u64 + 3) ^ ((l as u64) << 17);
        let w3 = a & b.rotate_right(7);
        let w4 = (w3 ^ (a >> 3)) & (b ^ 0x5555_5555_5555_5555);
        let tag = l as u64;
        lanes.push([en, a, b, w3, w4, tag]);
    }
    simd_co.fill(&layout, &lanes, &mut table);

    // Fill permuted receive lanes (cyclic shift by 37).
    let recv_seg = layout.id("recv").unwrap();
    let recv_base = layout.word_range(recv_seg).start;
    for l in 0..n_lanes {
        let dst = (l + 37) % n_lanes;
        let row = recv_base + (dst << 3);
        table[row] = lanes[l][0];
        table[row + 1] = lanes[l][1];
        table[row + 3] = lanes[l][3];
        table[row + 4] = lanes[l][4];
    }

    // Fill the arena and the reads, then the pointers.
    let arena: Vec<u64> = (0..16usize).map(|k| lanes[k][4] ^ (k as u64).wrapping_mul(0x1111_2222_3333_4444)).collect();
    let queries: Vec<(usize, u64)> = (0..16usize).map(|i| {
        let addr = (i * 7 + 3) & 15;
        (addr, arena[addr])
    }).collect();
    let fill_lookup = |table: &mut [u64], arena: &[u64], queries: &[(usize, u64)]| {
        let arena_at = layout.word_range(layout.id("arena").unwrap()).start;
        table[arena_at..arena_at + arena.len()].copy_from_slice(arena);
        let reads_at = layout.word_range(layout.id("reads").unwrap()).start;
        for (i, &(addr, val)) in queries.iter().enumerate() {
            table[reads_at + 4 * i..reads_at + 4 * i + 3].copy_from_slice(&[1, addr as u64, val]);
        }
        lookup_co.fill_pointers(&layout, table);
    };
    fill_lookup(&mut table, &arena, &queries);

    // Build SlabOuterLabParams (`DEFAULT_SLAB_BRIDGE_L2 = 0`).
    let params = SlabOuterLabParams::for_layout_with_tier(&layout, SecurityTier::Everyday80).unwrap();
    assert_eq!(params.bit_vars, layout.bit_vars());
    assert_eq!(params.bridge_l2(), 0);
    assert!(Arc::ptr_eq(&params.outerlab, &SlabOuterLabParams::for_layout_with_tier(&layout, SecurityTier::Everyday80).unwrap().outerlab));

    // Prove via SlabOuterLabProver + verify via SlabOuterLabVerifier.
    let mut rng = XofRng::from_seed([0x5A; 32]);
    let mut tp = BinTranscript::new(b"spine-outerlab-multi");
    let mut sp =
        SlabOuterLabProver::commit(params.clone(), layout.clone(), table.clone(), b"multi-co", &mut rng, &mut tp)
            .unwrap();
    let p_simd = sp.run(&simd_co, &mut rng, &mut tp).unwrap();
    let p_lookup = sp.run(&lookup_co, &mut rng, &mut tp).unwrap();
    let p_chan = sp.run(&chan_co, &mut rng, &mut tp).unwrap();
    let opening = sp.open(&mut tp).unwrap();

    let sizes = opening.bytes(&params);
    let wire = opening.to_bytes(&params);
    eprintln!("SlabOuterLabProof bytes = {} ({sizes:?})", wire.len());
    assert_eq!(&wire[..4], &SLAB_OUTERLAB_MAGIC);
    assert_eq!(wire.len(), sizes.total());
    // Compare directly against reference `BinPcs` (`SlabProver`) opening on the identical table.
    let mut ref_rng = XofRng::from_seed([0x5A; 32]);
    let mut ref_tp = BinTranscript::new(b"spine-binpcs-ref");
    let mut ref_sp = dsig_slab::SlabProver::commit(
        layout.clone(),
        table.clone(),
        dsig_binfield::BinTarget::Qrom128,
        dsig_binfield::Destination::Chain,
        b"multi-co",
        &mut ref_tp,
    )
    .unwrap();
    let _ = ref_sp.run(&simd_co, &mut ref_rng, &mut ref_tp).unwrap();
    let _ = ref_sp.run(&lookup_co, &mut ref_rng, &mut ref_tp).unwrap();
    let _ = ref_sp.run(&chan_co, &mut ref_rng, &mut ref_tp).unwrap();
    let ref_open = ref_sp.open(&mut ref_tp).unwrap();
    let ref_pcs_bytes = ref_open.pcs.to_bytes().len();
    eprintln!(
        "SlabOuterLabProof = {} B ({:.2} KiB) vs BinPcs(Qrom128) opening = {} B ({:.2} KiB) | overhead (magic+root+batch+bridge) = {} B",
        wire.len(),
        wire.len() as f64 / 1024.0,
        ref_pcs_bytes,
        ref_pcs_bytes as f64 / 1024.0,
        sizes.magic + sizes.root + sizes.batch + sizes.bridge,
    );
    assert!(
        sizes.magic + sizes.root + sizes.batch + sizes.bridge < 5 * 1024,
        "SlabOuterLab non-OuterLab71 overhead must stay < 5 KiB, got {:?}",
        sizes
    );
    assert!(
        wire.len() < ref_pcs_bytes && wire.len() < 64 * 1024,
        "SlabOuterLabProof ({} B) must be smaller than BinPcs ({ref_pcs_bytes} B) and < 64 KiB ({sizes:?})",
        wire.len()
    );

    // Canonical codec roundtrip + malformed rejection.
    let decoded = SlabOuterLabProof::from_bytes(&params, &wire).unwrap();
    assert_eq!(decoded, opening);
    assert!(SlabOuterLabProof::from_bytes(&params, &wire[..wire.len() - 1]).is_none());
    let mut trailing = wire.clone();
    trailing.push(0);
    assert!(SlabOuterLabProof::from_bytes(&params, &trailing).is_none());
    let mut bad_magic = wire;
    bad_magic[0] ^= 1;
    assert!(SlabOuterLabProof::from_bytes(&params, &bad_magic).is_none());

    // Honest verification succeeds.
    let mut tv = BinTranscript::new(b"spine-outerlab-multi");
    let mut sv = SlabOuterLabVerifier::new(params.clone(), layout.clone(), &decoded.root, b"multi-co", &mut tv).unwrap();
    sv.run(&simd_co, &p_simd, &mut tv).unwrap();
    sv.run(&lookup_co, &p_lookup, &mut tv).unwrap();
    sv.run(&chan_co, &p_chan, &mut tv).unwrap();
    sv.finish(&decoded, &mut tv).unwrap();

    // Direct low-level commit_slab_outerlab / prove_slab_outerlab / verify_slab_outerlab roundtrip.
    let bits = Bits { layout: &layout, words: &table };
    let mut tp2 = BinTranscript::new(b"spine-outerlab-direct");
    let cstate = commit_slab_outerlab(&params, &bits, &mut rng, &mut tp2).unwrap();
    let (pr_s, mut claims) = simd_co.prove(&bits, &mut rng, &mut tp2).unwrap();
    let (pr_lk, c_lk) = lookup_co.prove(&bits, &mut rng, &mut tp2).unwrap();
    let (pr_ch, c_ch) = chan_co.prove(&bits, &mut rng, &mut tp2).unwrap();
    claims.extend(c_lk);
    claims.extend(c_ch);
    let direct_open = prove_slab_outerlab(&params, &bits, cstate, &claims, &mut tp2).unwrap();
    assert!(direct_open.to_bytes(&params).len() < ref_pcs_bytes && direct_open.to_bytes(&params).len() < 64 * 1024);

    let mut tv2 = BinTranscript::new(b"spine-outerlab-direct");
    bind_slab_outerlab(&params, &direct_open.root, &mut tv2).unwrap();
    let mut vclaims = simd_co.verify(&layout, &pr_s, &mut tv2).unwrap();
    vclaims.extend(lookup_co.verify(&layout, &pr_lk, &mut tv2).unwrap());
    vclaims.extend(chan_co.verify(&layout, &pr_ch, &mut tv2).unwrap());
    verify_slab_outerlab(&params, &direct_open.root, &vclaims, &direct_open, &mut tv2).unwrap();

    // Tamper 1: 1-bit witness flip on a SIMD word -> rejected by SimdWordAndCo or opening!
    let mut bad_table = table.clone();
    bad_table[layout.word_range(layout.id("simd").unwrap()).start + 3] ^= 1 << 9;
    let mut tp_bad = BinTranscript::new(b"spine-outerlab-bad-wit");
    let mut sp_bad =
        SlabOuterLabProver::commit(params.clone(), layout.clone(), bad_table, b"multi-co", &mut rng, &mut tp_bad)
            .unwrap();
    let p_simd_bad = sp_bad.run(&simd_co, &mut rng, &mut tp_bad).unwrap();
    let p_lookup_bad = sp_bad.run(&lookup_co, &mut rng, &mut tp_bad).unwrap();
    let p_chan_res = sp_bad.run(&chan_co, &mut rng, &mut tp_bad);
    if let Ok(p_chan_bad) = p_chan_res {
        let open_bad = sp_bad.open(&mut tp_bad).unwrap();
        let mut tv_bad = BinTranscript::new(b"spine-outerlab-bad-wit");
        let mut sv_bad =
            SlabOuterLabVerifier::new(params.clone(), layout.clone(), &open_bad.root, b"multi-co", &mut tv_bad).unwrap();
        let ok = sv_bad
            .run(&simd_co, &p_simd_bad, &mut tv_bad)
            .is_ok()
            && sv_bad.run(&lookup_co, &p_lookup_bad, &mut tv_bad).is_ok()
            && sv_bad.run(&chan_co, &p_chan_bad, &mut tv_bad).is_ok()
            && sv_bad.finish(&open_bad, &mut tv_bad).is_ok();
        assert!(!ok, "1-bit witness tamper must be rejected");
    }

    // Tamper 2: mutate SlabOuterLabProof fields (batch, bridge parity, bridge count+2, opening, root) -> rejected!
    let check_tampered = |mutated: &SlabOuterLabProof| -> Result<(), WrapError> {
        let mut tv_m = BinTranscript::new(b"spine-outerlab-multi");
        let mut sv_m =
            SlabOuterLabVerifier::new(params.clone(), layout.clone(), &mutated.root, b"multi-co", &mut tv_m).unwrap();
        sv_m.run(&simd_co, &p_simd, &mut tv_m).map_err(|_| WrapError::Shape)?;
        sv_m.run(&lookup_co, &p_lookup, &mut tv_m).map_err(|_| WrapError::Shape)?;
        sv_m.run(&chan_co, &p_chan, &mut tv_m).map_err(|_| WrapError::Shape)?;
        sv_m.finish(mutated, &mut tv_m)
    };

    let mut bad_batch = opening.clone();
    bad_batch.batch.value ^= BinExt::ONE;
    assert!(matches!(check_tampered(&bad_batch), Err(WrapError::Batch(_))));

    let mut bad_parity = opening.clone();
    bad_parity.bridge.counts[0] += 1;
    assert_eq!(check_tampered(&bad_parity), Err(WrapError::Bridge(BridgeError::Parity)));

    let max_c = (1i64 << params.bridge_l1) + 2 * BRIDGE_MASK_MAX;
    let slot = opening.bridge.counts.iter().position(|&c| c + 2 <= max_c).unwrap();
    let mut bad_even = opening.clone();
    bad_even.bridge.counts[slot] += 2;
    assert!(matches!(
        check_tampered(&bad_even),
        Err(WrapError::Opening(OuterLab71VerifyError::SumcheckFinalMismatch))
    ));

    let mut bad_uv = opening.clone();
    bad_uv.opening.u_v[0] = bad_uv.opening.u_v[0].add(&Ring71Coeff::one());
    assert!(matches!(check_tampered(&bad_uv), Err(WrapError::Opening(_))));

    let mut bad_root = opening.clone();
    bad_root.root.0[0] = bad_root.root.0[0].add(&Ring71Coeff::one());
    assert!(check_tampered(&bad_root).is_err());

    // Tamper 3: forge a claim value directly into verify_slab_outerlab -> rejected!
    let mut bad_claims = vclaims.clone();
    bad_claims[0].1 ^= BinExt::ONE;
    let mut tv_fc = BinTranscript::new(b"spine-outerlab-direct");
    bind_slab_outerlab(&params, &direct_open.root, &mut tv_fc).unwrap();
    let _ = simd_co.verify(&layout, &pr_s, &mut tv_fc).unwrap();
    let _ = lookup_co.verify(&layout, &pr_lk, &mut tv_fc).unwrap();
    let _ = chan_co.verify(&layout, &pr_ch, &mut tv_fc).unwrap();
    assert!(matches!(
        verify_slab_outerlab(&params, &direct_open.root, &bad_claims, &direct_open, &mut tv_fc),
        Err(WrapError::Batch(_))
    ));

    // Tamper 4 (Root-Swap Regression): verifier binds `trusted_root` (table A), while attacker
    // commits a different valid witness `other_table` (table B) to `other_root != trusted_root`,
    // runs every coprocessor prover on table B under the verifier's `trusted_root` transcript,
    // and opens table B against `other_root`. Both `SlabOuterLabVerifier::finish` and
    // `verify_slab_outerlab` MUST reject with `WrapError::RootMismatch`.
    let mut other_table = vec![0u64; layout.words()];
    let mut other_lanes = Vec::with_capacity(n_lanes);
    for l in 0..n_lanes {
        let en = u64::from(l % 2 == 0);
        let a = 0x5566_7788_99aa_bbccu64.wrapping_mul(l as u64 + 7) ^ 0x1337_beef_cafe_0001;
        let b = 0x0123_4567_89ab_cdefu64.wrapping_mul(l as u64 + 5) ^ ((l as u64) << 11);
        let w3 = a & b.rotate_right(7);
        let w4 = (w3 ^ (a >> 3)) & (b ^ 0x5555_5555_5555_5555);
        other_lanes.push([en, a, b, w3, w4, (l ^ 0x55) as u64]);
    }
    simd_co.fill(&layout, &other_lanes, &mut other_table);
    for l in 0..n_lanes {
        let dst = (l + 37) % n_lanes;
        let row = recv_base + (dst << 3);
        other_table[row] = other_lanes[l][0];
        other_table[row + 1] = other_lanes[l][1];
        other_table[row + 3] = other_lanes[l][3];
        other_table[row + 4] = other_lanes[l][4];
    }
    let other_arena: Vec<u64> =
        (0..16usize).map(|k| other_lanes[k][4] ^ (k as u64).wrapping_mul(0xaaaa_bbbb_cccc_dddd)).collect();
    let other_queries: Vec<(usize, u64)> = (0..16usize)
        .map(|i| {
            let addr = (i * 5 + 1) & 15;
            (addr, other_arena[addr])
        })
        .collect();
    fill_lookup(&mut other_table, &other_arena, &other_queries);
    assert_ne!(other_table, table);

    let mut rng_trust = XofRng::from_seed([0x71; 32]);
    let mut tp_atk = BinTranscript::new(b"spine-outerlab-root-swap");
    let sp_trust = SlabOuterLabProver::commit(
        params.clone(),
        layout.clone(),
        table.clone(),
        b"root-swap-stmt",
        &mut rng_trust,
        &mut tp_atk,
    )
    .unwrap();
    let trusted_root = sp_trust.root().clone();

    let mut rng_other = XofRng::from_seed([0x72; 32]);
    let mut tp_dummy = BinTranscript::new(b"spine-outerlab-root-swap-dummy");
    let mut sp_other = SlabOuterLabProver::commit(
        params.clone(),
        layout.clone(),
        other_table.clone(),
        b"root-swap-stmt",
        &mut rng_other,
        &mut tp_dummy,
    )
    .unwrap();
    assert_ne!(sp_other.root(), &trusted_root);

    let p_simd_atk = sp_other.run(&simd_co, &mut rng_other, &mut tp_atk).unwrap();
    let p_shout_atk = sp_other.run(&lookup_co, &mut rng_other, &mut tp_atk).unwrap();
    let p_chan_atk = sp_other.run(&chan_co, &mut rng_other, &mut tp_atk).unwrap();
    let swapped_opening = sp_other.open(&mut tp_atk).unwrap();
    assert_ne!(swapped_opening.root, trusted_root);

    let mut tv_swap = BinTranscript::new(b"spine-outerlab-root-swap");
    let mut sv_swap = SlabOuterLabVerifier::new(
        params.clone(),
        layout.clone(),
        &trusted_root,
        b"root-swap-stmt",
        &mut tv_swap,
    )
    .unwrap();
    sv_swap.run(&simd_co, &p_simd_atk, &mut tv_swap).unwrap();
    sv_swap.run(&lookup_co, &p_shout_atk, &mut tv_swap).unwrap();
    sv_swap.run(&chan_co, &p_chan_atk, &mut tv_swap).unwrap();
    assert_eq!(sv_swap.finish(&swapped_opening, &mut tv_swap), Err(WrapError::RootMismatch));

    // Low-level `verify_slab_outerlab` defense-in-depth check: exact same forged opening passes
    // cryptographically against `swapped_low.root`, but fails with `RootMismatch` against `trusted_root`.
    let other_bits = Bits { layout: &layout, words: &other_table };
    let mut tp_low_dummy = BinTranscript::new(b"spine-outerlab-low-dummy");
    let other_cstate = commit_slab_outerlab(&params, &other_bits, &mut rng_other, &mut tp_low_dummy).unwrap();
    assert_ne!(other_cstate.root(), &trusted_root);
    let mut tp_low_atk = BinTranscript::new(b"spine-outerlab-low-swap");
    bind_slab_outerlab(&params, &trusted_root, &mut tp_low_atk).unwrap();
    let (pr_s_atk, mut claims_atk) = simd_co.prove(&other_bits, &mut rng_other, &mut tp_low_atk).unwrap();
    let (pr_sh_atk, c_sh_atk) = lookup_co.prove(&other_bits, &mut rng_other, &mut tp_low_atk).unwrap();
    let (pr_ch_atk, c_ch_atk) = chan_co.prove(&other_bits, &mut rng_other, &mut tp_low_atk).unwrap();
    claims_atk.extend(c_sh_atk);
    claims_atk.extend(c_ch_atk);
    let swapped_low = prove_slab_outerlab(&params, &other_bits, other_cstate, &claims_atk, &mut tp_low_atk).unwrap();

    let mut tv_low_swap = BinTranscript::new(b"spine-outerlab-low-swap");
    bind_slab_outerlab(&params, &trusted_root, &mut tv_low_swap).unwrap();
    let mut vclaims_atk = simd_co.verify(&layout, &pr_s_atk, &mut tv_low_swap).unwrap();
    vclaims_atk.extend(lookup_co.verify(&layout, &pr_sh_atk, &mut tv_low_swap).unwrap());
    vclaims_atk.extend(chan_co.verify(&layout, &pr_ch_atk, &mut tv_low_swap).unwrap());
    assert_eq!(
        verify_slab_outerlab(&params, &trusted_root, &vclaims_atk, &swapped_low, &mut tv_low_swap.clone()),
        Err(WrapError::RootMismatch)
    );
    verify_slab_outerlab(&params, &swapped_low.root, &vclaims_atk, &swapped_low, &mut tv_low_swap).unwrap();
}

/// Finding F-1 regression: bare `prove_claim_batch` / `verify_claim_batch`, standalone
/// `prove_slab_outerlab` / `verify_slab_outerlab`, `SlabOuterLabProver::push_claims`, and Tier-0
/// `submit_tier0_folded_opening` / `verify_aggregated_labinius71_subset` all bind external claim
/// points before drawing `gamma`, defeating the adaptive false-claim point-selection forgery where
/// a prover sees `gamma` after `(v0 = 1, v1 = 1)` on `m(x) = eq(x, 0)` and picks false points
/// `z0 = (gamma, 0..0)` (`m~(z0) = 1 ^ gamma != 1`) and `z1 = (1, 0..0)` (`m~(z1) = 0 != 1`)
/// satisfying `m~(z0) ^ gamma * m~(z1) == 1 ^ gamma == v0 ^ gamma * v1`.
#[test]
fn bare_claim_batch_and_tier0_bind_external_claim_points() {
    use dsig_compress::labinius71::{
        AggregatedLaBinius71Params, aggregate_labinius71_into_single_outer_lab,
        bind_tier0_for_aggregation, commit_tier0_for_aggregation, submit_tier0_folded_opening,
        verify_aggregated_labinius71_subset,
    };
    use dsig_compress::{
        SlabOuterLabParams, SlabOuterLabProver, SlabOuterLabVerifier, commit_slab_outerlab, prove_claim_batch,
        prove_slab_outerlab, verify_claim_batch, verify_slab_outerlab,
    };
    use dsig_field::transcript::Transcript;
    use dsig_slab::{Bits, Layout};

    let mut rng = XofRng::from_seed([0xA7; 32]);
    let layout = Layout::new(&[("seg", 13)]).unwrap();
    let n = layout.bit_vars();
    // `m(x) = eq(x, 0)`: `m~(z[0], 0..0) = 1 ^ z[0]`.
    let mut table_words = vec![0u64; layout.words()];
    table_words[0] = 1;
    let bits = Bits { layout: &layout, words: &table_words };

    let false_claims_for_gamma = |gamma: BinExt| -> Vec<(Vec<BinExt>, BinExt)> {
        let mut z0 = vec![BinExt::ZERO; n];
        z0[0] = gamma;
        let mut z1 = vec![BinExt::ZERO; n];
        z1[0] = BinExt::ONE;
        assert_ne!(dsig_binfield::poly::mle_eval_bits(&table_words, &z0), BinExt::ONE);
        assert_ne!(dsig_binfield::poly::mle_eval_bits(&table_words, &z1), BinExt::ONE);
        vec![(z0, BinExt::ONE), (z1, BinExt::ONE)]
    };

    // 1. Standalone bare `prove_claim_batch` / `verify_claim_batch`: honest claims pass; adaptive
    //    false claims solved for an unbound `gamma` are refused by `FinalCheck` (and accepted if
    //    `bind_claims` omits `z`!).
    let honest = vec![(vec![BinExt::ZERO; n], BinExt::ONE), (vec![BinExt::ONE; n], BinExt::ZERO)];
    let (hbatch, _) = prove_claim_batch(&table_words, &honest, &mut BinTranscript::new(b"f1-bare-ok")).unwrap();
    verify_claim_batch(&honest, &hbatch, &mut BinTranscript::new(b"f1-bare-ok")).unwrap();

    let gamma_bare = {
        let mut probe = BinTranscript::new(b"f1-bare-atk");
        probe.absorb_words(b"head", &[n as u64, 2]);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.challenge_ext()
    };
    let forged_claims = false_claims_for_gamma(gamma_bare);
    let (fbatch, _) = prove_claim_batch(&table_words, &forged_claims, &mut BinTranscript::new(b"f1-bare-atk")).unwrap();
    assert!(
        verify_claim_batch(&forged_claims, &fbatch, &mut BinTranscript::new(b"f1-bare-atk")).is_err(),
        "bare verify_claim_batch must refuse adaptive false-claim point forgery"
    );

    // 2. Standalone `prove_slab_outerlab` AND wrapper `SlabOuterLabProver::push_claims`.
    let outerlab = SlabOuterLabParams::for_layout_with_tier(&layout, SecurityTier::Everyday80).unwrap();
    let mut tp = BinTranscript::new(b"f1-outerlab-bare");
    let cstate = commit_slab_outerlab(&outerlab, &bits, &mut rng, &mut tp).unwrap();
    let root = cstate.root().clone();
    let gamma_outerlab = {
        let mut probe = tp.clone();
        probe.absorb_header(b"open", &outerlab.descriptor());
        probe.absorb_header(b"open", &root.to_wire_bytes());
        probe.absorb_words(b"head", &[n as u64, 2]);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.challenge_ext()
    };
    let outerlab_forged = false_claims_for_gamma(gamma_outerlab);
    let proof_bare = prove_slab_outerlab(&outerlab, &bits, cstate, &outerlab_forged, &mut tp).unwrap();
    let mut tv = BinTranscript::new(b"f1-outerlab-bare");
    dsig_compress::bind_slab_outerlab(&outerlab, &root, &mut tv).unwrap();
    assert!(
        verify_slab_outerlab(&outerlab, &root, &outerlab_forged, &proof_bare, &mut tv).is_err(),
        "standalone verify_slab_outerlab must refuse adaptive false-claim point forgery"
    );

    let mut tp_w = BinTranscript::new(b"f1-outerlab-wrap");
    let mut sp = SlabOuterLabProver::commit(outerlab.clone(), layout.clone(), table_words.clone(), b"stmt", &mut rng, &mut tp_w).unwrap();
    let wroot = sp.root().clone();
    let gamma_wrap = {
        let mut probe = tp_w.clone();
        probe.absorb_header(b"open", &outerlab.descriptor());
        probe.absorb_header(b"open", &wroot.to_wire_bytes());
        probe.absorb_count(b"head", 2);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.challenge_ext()
    };
    let wrap_forged = false_claims_for_gamma(gamma_wrap);
    sp.push_claims(wrap_forged.clone(), &mut tp_w);
    let proof_wrap = sp.open(&mut tp_w).unwrap();
    let mut tv_w = BinTranscript::new(b"f1-outerlab-wrap");
    let mut sv = SlabOuterLabVerifier::new(outerlab, layout.clone(), &wroot, b"stmt", &mut tv_w).unwrap();
    sv.push_claims(wrap_forged, &mut tv_w);
    assert!(
        sv.finish(&proof_wrap, &mut tv_w).is_err(),
        "SlabOuterLabVerifier::push_claims must refuse adaptive false-claim point forgery"
    );

    // 3. Tier-0 client aggregation (`submit_tier0_folded_opening` / `verify_aggregated_labinius71_subset`).
    let agg_params = AggregatedLaBinius71Params::with_tier(n, 2, SecurityTier::Everyday80).unwrap();
    let mut tc0 = BinTranscript::new(b"f1-tier0-c0");
    let mut tc1 = BinTranscript::new(b"f1-tier0-c1");
    let c0 = commit_tier0_for_aggregation(&agg_params, &bits, &mut tc0).unwrap();
    let c1 = commit_tier0_for_aggregation(&agg_params, &bits, &mut tc1).unwrap();
    let (r0, r1) = (c0.root().clone(), c1.root().clone());
    let gamma_tier0 = {
        let mut probe = tc0.clone();
        probe.absorb_header(b"open", &agg_params.descriptor());
        probe.absorb_header(b"open", &r0.to_wire_bytes());
        probe.absorb_words(b"head", &[n as u64, 2]);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.absorb_ext(b"v", &[BinExt::ONE]);
        probe.challenge_ext()
    };
    let tier0_forged = false_claims_for_gamma(gamma_tier0);
    let sub0_forged = submit_tier0_folded_opening(&agg_params, &bits, c0, &tier0_forged, &mut tc0).unwrap();
    let sub1_honest = submit_tier0_folded_opening(&agg_params, &bits, c1, &honest, &mut tc1).unwrap();

    let mut agg_trs = {
        let mut t0 = BinTranscript::new(b"f1-tier0-c0");
        let mut t1 = BinTranscript::new(b"f1-tier0-c1");
        bind_tier0_for_aggregation(&agg_params, &r0, &mut t0).unwrap();
        bind_tier0_for_aggregation(&agg_params, &r1, &mut t1).unwrap();
        [t0, t1]
    };
    assert!(
        aggregate_labinius71_into_single_outer_lab(
            &agg_params,
            vec![sub0_forged, sub1_honest],
            &[tier0_forged.as_slice(), honest.as_slice()],
            &mut agg_trs,
            &mut Transcript::new(b"f1-tier0-agg"),
        )
        .is_err(),
        "Tier-0 aggregator/verifier must refuse adaptive false-claim point forgery"
    );

    // Positive control: honest claims aggregate and verify cleanly.
    let mut tc0_ok = BinTranscript::new(b"f1-tier0-c0-ok");
    let mut tc1_ok = BinTranscript::new(b"f1-tier0-c1-ok");
    let c0_ok = commit_tier0_for_aggregation(&agg_params, &bits, &mut tc0_ok).unwrap();
    let c1_ok = commit_tier0_for_aggregation(&agg_params, &bits, &mut tc1_ok).unwrap();
    let (r0_ok, r1_ok) = (c0_ok.root().clone(), c1_ok.root().clone());
    let s0_ok = submit_tier0_folded_opening(&agg_params, &bits, c0_ok, &honest, &mut tc0_ok).unwrap();
    let s1_ok = submit_tier0_folded_opening(&agg_params, &bits, c1_ok, &honest, &mut tc1_ok).unwrap();
    let make_ok_trs = || {
        let mut t0 = BinTranscript::new(b"f1-tier0-c0-ok");
        let mut t1 = BinTranscript::new(b"f1-tier0-c1-ok");
        bind_tier0_for_aggregation(&agg_params, &r0_ok, &mut t0).unwrap();
        bind_tier0_for_aggregation(&agg_params, &r1_ok, &mut t1).unwrap();
        [t0, t1]
    };
    let mut trs_a = make_ok_trs();
    let agg_ok = aggregate_labinius71_into_single_outer_lab(
        &agg_params,
        vec![s0_ok, s1_ok],
        &[honest.as_slice(), honest.as_slice()],
        &mut trs_a,
        &mut Transcript::new(b"f1-tier0-agg-ok"),
    )
    .unwrap();
    let mut trs_v = make_ok_trs();
    verify_aggregated_labinius71_subset(
        &agg_params,
        &[r0_ok, r1_ok],
        &[honest.as_slice(), honest.as_slice()],
        &agg_ok,
        &mut trs_v,
        &mut Transcript::new(b"f1-tier0-agg-ok"),
    )
    .unwrap();
}

/// The `SLBZ` v2 drivers take claims from outside through
/// `SlabLaBinius71ZkProver::push_claims` / `SlabLaBinius71ZkVerifier::push_claims`. Such a claim
/// is part of the statement: the opening's batch absorbs each claim's point and value before it
/// draws the batching coefficient, and `push_claims` absorbs them once more where they enter. A
/// receiver therefore accepts only with the sender's points and values, and a claim the table
/// does not satisfy has no accepted opening here.
#[test]
fn slbz_pushed_claims_are_part_of_the_statement() {
    use dsig_binfield::GF2_64;
    use dsig_compress::{
        LaBinius71Error, SlabLaBinius71ZkParams, SlabLaBinius71ZkProof, SlabLaBinius71ZkProver,
        SlabLaBinius71ZkVerifier,
    };
    use dsig_slab::Layout;

    type Claims = Vec<(Vec<BinExt>, BinExt)>;

    let layout = Layout::new(&[("w", 12)]).unwrap();
    let n = layout.bit_vars();
    let params = SlabLaBinius71ZkParams::for_layout_with_tier(&layout, SecurityTier::Everyday80).unwrap();
    let mut rng = XofRng::from_seed([0xB5; 32]);
    let words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
    let mut point = || -> Vec<BinExt> { (0..n).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect() };
    let (z0, z1) = (point(), point());
    let claims: Claims = vec![(z0.clone(), mle_eval_bits(&words, &z0)), (z1.clone(), mle_eval_bits(&words, &z1))];

    // The sender. An opening may refuse its own mask (`ParityMaskRejected`), and the sender then
    // commits again; `None` when eight commitments in a row end that way.
    let prove = |pushed: &Claims, seed: u8| -> Option<Result<SlabLaBinius71ZkProof, LaBinius71Error>> {
        let mut rng = XofRng::from_seed([seed; 32]);
        for _ in 0..8 {
            let mut t = BinTranscript::new(b"slbz-pushed-claims");
            let mut sp = match SlabLaBinius71ZkProver::commit(params.clone(), layout.clone(), words.clone(), b"stmt", &mut rng, &mut t) {
                Ok(sp) => sp,
                Err(e) => return Some(Err(e)),
            };
            sp.push_claims(pushed.clone(), &mut t);
            match sp.open(&mut rng, &mut t) {
                Err(LaBinius71Error::ParityMaskRejected | LaBinius71Error::RowFoldRejected) => continue,
                other => return Some(other),
            }
        }
        None
    };
    let verify = |pushed: &Claims, proof: &SlabLaBinius71ZkProof| -> Result<(), LaBinius71Error> {
        let mut t = BinTranscript::new(b"slbz-pushed-claims");
        let mut sv = SlabLaBinius71ZkVerifier::new(params.clone(), layout.clone(), &proof.root, b"stmt", &mut t)?;
        sv.push_claims(pushed.clone(), &mut t);
        sv.finish(proof, &mut t)
    };

    let proof = prove(&claims, 0x51).expect("an opening within eight commitments").unwrap();
    verify(&claims, &proof).unwrap();

    // Another value.
    let mut other_value = claims.clone();
    other_value[1].1 ^= BinExt::ONE;
    assert!(verify(&other_value, &proof).is_err(), "a pushed claim's value is part of the statement");

    // Another point, with the value the table has there: a true claim, and not the one proved.
    let mut other_point = claims.clone();
    other_point[0].0[3] ^= BinExt::ONE;
    other_point[0].1 = mle_eval_bits(&words, &other_point[0].0);
    assert!(verify(&other_point, &proof).is_err(), "a pushed claim's point is part of the statement");

    // One claim fewer, and the same claims in the other order.
    assert!(verify(&claims[..1].to_vec(), &proof).is_err(), "the number of pushed claims is part of the statement");
    let swapped: Claims = vec![claims[1].clone(), claims[0].clone()];
    assert!(verify(&swapped, &proof).is_err(), "the order of pushed claims is part of the statement");

    // A claim the table does not satisfy, pushed by both sides: whatever the sender's opening
    // returns, the receiver does not accept it.
    if let Some(Ok(opened)) = prove(&other_value, 0x52) {
        assert!(verify(&other_value, &opened).is_err(), "a false pushed claim has no accepted opening");
    }
}

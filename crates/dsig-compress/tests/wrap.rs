//! The wrapped `Keccak-GKR` end to end on a small table, and the mutations it must reject.

use std::sync::Arc;

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_compress::wrap::gkr_proof_len;
use dsig_compress::{
    BinClaim, BridgeError, WrapError, WrapParams, WrappedProof, prove_wrapped, verify_wrapped,
};
use dsig_field::Ext5;
use dsig_field::keccak::{State, keccak_f};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Variant, stacked_boundary_words};
use dsig_lattice_pcs::fold_rel::BridgeMaskClaim;
use dsig_lattice_pcs::outer_lab::{TCommitMsg, pack_l2_witness, unpack_l2_witness};
use dsig_lattice_pcs::params::{BRIDGE_MASK_MAX, ColumnKind};
use dsig_lattice_pcs::ring71::{DEG71, Ring71Coeff};
use dsig_lattice_pcs::tail::{TailError, ceil_sqrt};
use dsig_lattice_pcs::verifier::AkitaVerifyError;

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
    let params = WrapParams::new(INSTANCES).unwrap();
    let params_again = WrapParams::new(INSTANCES).unwrap();
    assert!(Arc::ptr_eq(&params.akita, &params_again.akita), "CRS must be cached in OnceLock");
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
    assert_eq!(sizes.gkr, gkr_proof_len(Variant::Keccak24, INSTANCES));
    let back = WrappedProof::from_bytes(&params, sizes.gkr, &bytes).unwrap();
    assert_eq!(back, proof);
    verify(&params, &back).unwrap();
    assert!(WrappedProof::from_bytes(&params, sizes.gkr, &bytes[..bytes.len() - 1]).is_none());

    // Another split of the bridge is another proof system: the proof does not transfer.
    let other = WrapParams::with_bridge_l2(INSTANCES, 0).unwrap();
    assert!(verify(&other, &proof).is_err());
    let proof2 = prove(&other, &ins);
    verify(&other, &proof2).unwrap();
    assert!(proof2.bytes(&other).bridge < sizes.bridge);
}

#[test]
fn extra_claims_are_discharged_by_the_same_opening() {
    let params = WrapParams::new(INSTANCES).unwrap();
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
    let params = WrapParams::new(INSTANCES).unwrap();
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
    let params = WrapParams::new(INSTANCES).unwrap();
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
            match WrappedProof::from_bytes(&params, sizes.gkr, &bad) {
                Some(p) => assert!(verify(&params, &p).is_err(), "flipped byte {at} accepted"),
                None => {}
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
    use dsig_compress::{prove_batch, prove_bridge_with_masks, sample_bridge_masks};
    use dsig_lattice_pcs::commit::commit_bits_packed_with_mask;
    use dsig_lattice_pcs::prover::prove_open_linear_with_mask;

    let params = WrapParams::new(INSTANCES).unwrap();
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
    let state = commit_bits_packed_with_mask(&params.akita, &table, masks, [0x11; 32]);
    let root_bytes = state.root.to_wire_bytes();
    let mut t = BinTranscript::new(b"wrap-test");
    t.absorb(b"dsig-compress/params", &params.descriptor());
    let mut replay = t.clone();
    let (_, gkr) = dsig_keccak_gkr::prove(Variant::Keccak24, &root_bytes, &ins, &mut t);
    let claims = dsig_keccak_gkr::verify(Variant::Keccak24, INSTANCES, &root_bytes, &gkr, &mut replay).unwrap();
    let (mut out_pt, mut in_pt) = (claims[0].point.clone(), claims[1].point.clone());
    out_pt.push(BinExt::ONE);
    in_pt.push(BinExt::ZERO);
    let claims: Vec<BinClaim> = vec![(out_pt, claims[0].value), (in_pt, claims[1].value)];
    assert_ne!(mle_eval_bits(&table, &claims[0].0), claims[0].1);
    assert_eq!(mle_eval_bits(&table, &claims[1].0), claims[1].1);

    let (batch, point) = prove_batch(&table, &claims, &mut t).unwrap();
    let (bridge, form) = prove_bridge_with_masks(&table, &point, params.bridge_l1, &state.mask_raw, &mut t).unwrap();
    let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
    let (_, opening) = prove_open_linear_with_mask(&params.akita, &state, &form, Some(mc), t.inner_mut()).unwrap();
    let forged = WrappedProof { root: state.root, gkr, batch, bridge, opening };
    assert!(matches!(verify(&params, &forged), Err(WrapError::Batch(_))));
}

#[test]
fn regression_tampered_outer_witness_and_blinded_bridge_are_rejected() {
    let params = WrapParams::new(INSTANCES).unwrap();
    let proof = prove(&params, &inputs(5));
    let (plan, _) = params.akita.lab_for(ColumnKind::Bit);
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
        Err(WrapError::Opening(AkitaVerifyError::Tail(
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
        Err(WrapError::Opening(AkitaVerifyError::SumcheckFinalMismatch))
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
    let params = WrapParams::new(INSTANCES).unwrap();
    let proof = prove(&params, &inputs(6));
    let (plan, _) = params.akita.lab_for(ColumnKind::Bit);
    let last = plan.rounds.last().unwrap();
    let count = last.bw * DEG71;
    let mut z = unpack_l2_witness(&proof.opening.outer_lab.final_witness, count).unwrap();
    z[0] = ceil_sqrt(last.out_bound_sq) as i64 + 1;
    let mut bad = proof.clone();
    bad.opening.outer_lab.final_witness = pack_l2_witness(&z).unwrap();
    assert_eq!(
        verify(&params, &bad),
        Err(WrapError::Opening(AkitaVerifyError::Tail(TailError::FinalL2Bound)))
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
    let full = WrapParams::new(INSTANCES).unwrap();
    let half = WrapParams::checkpointed(INSTANCES).unwrap();
    assert_eq!((half.io_vars, half.bit_vars), (full.bit_vars, full.bit_vars + 1));
    let ins = inputs(9);
    let proof = prove_v(&half, &ins);
    verify_v(&half, &proof).unwrap();
    let sizes = proof.bytes(&half);
    assert_eq!(sizes.gkr, gkr_proof_len(Variant::Keccak24Checkpointed, INSTANCES));
    assert!(100 * sizes.gkr < 53 * gkr_proof_len(Variant::Keccak24, INSTANCES), "{} bytes", sizes.gkr);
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
    assert!(WrapParams::for_variant(Variant::TurboShake12, INSTANCES, 1).is_none());

    let mut forged = WrapParams::checkpointed(INSTANCES).unwrap();
    forged.bit_vars = forged.io_vars;
    assert_eq!(forged.check(), Err(WrapError::Shape));
    assert_eq!(verify_v(&forged, &proof), Err(WrapError::Shape));
    let mut t = BinTranscript::new(b"wrap-test");
    assert!(matches!(
        prove_wrapped(&forged, forged.variant, &ins, &mut t, |_, _, _| Ok::<_, WrapError>((Vec::new(), ()))),
        Err(WrapError::Shape)
    ));
    let mut forged = WrapParams::new(INSTANCES).unwrap();
    forged.variant = Variant::Keccak24Checkpointed;
    assert_eq!(forged.check(), Err(WrapError::Shape));
}

#[test]
fn regression_a_wrong_midpoint_is_rejected() {
    use dsig_compress::{prove_batch, prove_bridge_with_masks, sample_bridge_masks, verify_batch, verify_bridge};
    use dsig_lattice_pcs::commit::commit_bits_packed_with_mask;
    use dsig_lattice_pcs::prover::prove_open_linear_with_mask;
    use dsig_lattice_pcs::verifier::verify_open_linear_with_mask;

    let params = WrapParams::checkpointed(INSTANCES).unwrap();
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
    let state = commit_bits_packed_with_mask(&params.akita, &table, masks, [0x22; 32]);
    let root_bytes = state.root.to_wire_bytes();
    let mut t = BinTranscript::new(b"wrap-test");
    t.absorb(b"dsig-compress/params", &params.descriptor());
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

    let (batch, point) = prove_batch(&table, &lifted, &mut t).unwrap();
    let (bridge, form) = prove_bridge_with_masks(&table, &point, params.bridge_l1, &state.mask_raw, &mut t).unwrap();
    let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
    let (_, opening) = prove_open_linear_with_mask(&params.akita, &state, &form, Some(mc), t.inner_mut()).unwrap();
    let forged = WrappedProof { root: state.root.clone(), gkr, batch, bridge, opening };
    assert!(matches!(verify_v(&params, &forged), Err(WrapError::Batch(_))));

    // Ablation: dropping the midpoint claims accepts the tampered table.
    let io_only: Vec<BinClaim> = vec![lifted[0].clone(), lifted[3].clone()];
    let mut pt = BinTranscript::new(b"wrap-test/ablation");
    let (batch, point) = prove_batch(&table, &io_only, &mut pt).unwrap();
    let (bridge, form) = prove_bridge_with_masks(&table, &point, params.bridge_l1, &state.mask_raw, &mut pt).unwrap();
    let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
    let (_, opening) = prove_open_linear_with_mask(&params.akita, &state, &form, Some(mc), pt.inner_mut()).unwrap();
    let mut vt = BinTranscript::new(b"wrap-test/ablation");
    let (vpoint, vvalue) = verify_batch(&io_only, &batch, &mut vt).unwrap();
    let vform = verify_bridge(&vpoint, vvalue, params.bridge_l1, &bridge, &mut vt).unwrap();
    let vmc = BridgeMaskClaim { eta_powers: &vform.eta_powers, mask_eval: vform.mask_eval };
    verify_open_linear_with_mask(
        &params.akita,
        &state.root,
        &vform,
        vform.value,
        ColumnKind::Bit,
        None,
        Some(vmc),
        &opening,
        vt.inner_mut(),
    )
    .unwrap();
}

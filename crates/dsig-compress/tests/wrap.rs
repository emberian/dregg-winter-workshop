//! The wrapped `Keccak-GKR` end to end on a small table, and the mutations it must reject.

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_compress::wrap::gkr_proof_len;
use dsig_compress::{BinClaim, BridgeError, WrapError, WrapParams, WrappedProof, prove_wrapped, verify_wrapped};
use dsig_field::keccak::{State, keccak_f};
use dsig_keccak_gkr::{Variant, stacked_boundary_words};
use dsig_lattice_pcs::labrador::{FINAL_MAX_ABS, FINAL_SIGNED_BITS, LabradorError, default_schedule, pack_signed, unpack_final_witness};
use dsig_lattice_pcs::params::ColumnKind;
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
fn honest_wrap_verifies_and_round_trips_through_bytes() {
    let params = WrapParams::new(INSTANCES).unwrap();
    assert_eq!(params.bit_vars, 15);
    let proof = prove(&params, &inputs(1));
    verify(&params, &proof).unwrap();

    let bytes = proof.to_bytes(&params);
    let sizes = proof.bytes(&params);
    assert_eq!(bytes.len(), sizes.total());
    assert_eq!(sizes.gkr, gkr_proof_len(Variant::Keccak24, INSTANCES));
    let back = WrappedProof::from_bytes(&params, sizes.gkr, &bytes).unwrap();
    assert_eq!(back, proof);
    verify(&params, &back).unwrap();
    assert!(WrappedProof::from_bytes(&params, sizes.gkr, &bytes[..bytes.len() - 1]).is_none());

    // Another split of the bridge is another proof system: the proof does not transfer.
    let other = WrapParams::with_bridge_l2(INSTANCES, 2).unwrap();
    assert!(verify(&other, &proof).is_err());
    let proof2 = prove(&other, &inputs(1));
    verify(&other, &proof2).unwrap();
    assert!(proof2.bytes(&other).bridge < sizes.bridge);
}

/// An extra claim on the committed table rides in the same opening, and a false one is rejected.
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
    // The honest proof does not prove a different value of the extra claim.
    assert!(check(&proof, v ^ BinExt::ONE).is_err());
    // A prover that claims a false value produces a proof the batch check rejects: the reduced
    // claim is the table's value at the sumcheck point, which no longer matches.
    let (_, forged, lie) = run(true);
    assert!(matches!(check(&forged, lie), Err(WrapError::Batch(_))));
}

/// The control for the test above. An extra protocol states a false value of the table at a
/// transcript point and checks nothing itself. If its claim is not handed to the wrap, prover and
/// verifier agree on everything and the lie is accepted; handed to the wrap, the same lie is
/// rejected. So it is the opening of the returned claim that carries the extra protocol's
/// soundness, and a wrap that discarded returned claims would be unsound.
#[test]
fn tooth_an_extra_claim_that_is_not_opened_would_let_a_lie_through() {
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
    // Neither proof passes under the other convention.
    assert!(check(&unopened, lie, true).is_err());
    assert!(check(&opened, lie, false).is_err());
}

/// Forged inner proof: any change to the GKR transcript, the batch rounds or the committed table.
#[test]
fn tooth_forged_inner_proofs_are_rejected() {
    let params = WrapParams::new(INSTANCES).unwrap();
    let ins = inputs(3);
    let proof = prove(&params, &ins);
    let bytes = proof.to_bytes(&params);
    let sizes = proof.bytes(&params);

    // Every byte region of the inner transcript: flip one bit in the GKR, the batch and the
    // bridge parts. A wrap that shipped the inner transcript without binding it to the opening
    // would accept some of these.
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

    // A proof for other inputs under this proof's root: the GKR is bound to the root.
    let other = prove(&params, &inputs(4));
    let mut spliced = other.clone();
    spliced.root = proof.root;
    assert!(verify(&params, &spliced).is_err());
    // This proof's root with the other proof's GKR transcript.
    let mut spliced = proof.clone();
    spliced.gkr = other.gkr.clone();
    assert!(verify(&params, &spliced).is_err());
}

/// A prover that commits a table which is not the permutation table (one output bit flipped)
/// and otherwise follows the protocol on the committed table. The GKR transcript is honest and
/// verifies on its own; the proof dies where the GKR's claims meet the committed table. A wrap
/// that opened the commitment at claims of its own choosing would accept this.
#[test]
fn tooth_a_committed_table_that_is_not_the_permutation_table_is_rejected() {
    use dsig_compress::{prove_batch, prove_bridge};
    use dsig_lattice_pcs::commit::commit_bits_packed;
    use dsig_lattice_pcs::prover::prove_open_linear;

    let params = WrapParams::new(INSTANCES).unwrap();
    let ins = inputs(7);
    let honest = prove(&params, &ins);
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

    // `prove_wrapped`, step by step, with the tampered table committed.
    let state = commit_bits_packed(&params.akita, &table, [0u8; 32]);
    assert_ne!(state.root, honest.root);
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
    // The output claim is false on the tampered table, the input claim is true.
    assert_ne!(mle_eval_bits(&table, &claims[0].0), claims[0].1);
    assert_eq!(mle_eval_bits(&table, &claims[1].0), claims[1].1);

    let (batch, point) = prove_batch(&table, &claims, &mut t).unwrap();
    let (bridge, form) = prove_bridge(&table, &point, params.bridge_l1, &mut t).unwrap();
    let (_, opening) = prove_open_linear(&params.akita, &state, form.weights(), t.inner_mut());
    let forged = WrappedProof { root: state.root, gkr, batch, bridge, opening };
    assert!(matches!(verify(&params, &forged), Err(WrapError::Batch(_))));
}

/// Tampered outer witness: the final `LaBRADOR` witness and the lattice commitments.
#[test]
fn tooth_tampered_outer_witness_is_rejected() {
    let params = WrapParams::new(INSTANCES).unwrap();
    let proof = prove(&params, &inputs(5));
    let bw = *default_schedule(params.akita.shape.labrador_witness_len(ColumnKind::Bit)).last().unwrap();
    let z = unpack_final_witness(&proof.opening.labrador.final_witness, bw).unwrap();
    let width = proof.opening.labrador.final_witness[0] as u32;

    // One coefficient of the final witness changed by one, staying inside the norm bound and the
    // wire width: only the Ajtai and linear checks can see it.
    let mut bumped = z.clone();
    let (j, k) = (bw / 2, 17);
    bumped[j][k] += if bumped[j][k] < 0 { 1 } else { -1 };
    let mut bad = proof.clone();
    bad.opening.labrador.final_witness = {
        let mut out = vec![width as u8];
        out.extend(pack_signed(&bumped, width));
        out
    };
    assert!(matches!(
        verify(&params, &bad),
        Err(WrapError::Opening(AkitaVerifyError::Labrador(
            LabradorError::LinearLane | LabradorError::AjtaiCommitment | LabradorError::Shape
        )))
    ));

    // A block commitment, an evaluation ring and the root.
    let mut bad = proof.clone();
    bad.opening.labrador.initial_blocks[0].0[0].0[0] += dsig_field::Fp::ONE;
    assert!(verify(&params, &bad).is_err());
    let mut bad = proof.clone();
    bad.opening.eval_rings[1][2].0[5] += dsig_field::Fp::ONE;
    assert!(verify(&params, &bad).is_err());
    let mut bad = proof.clone();
    bad.root.0[0].0[0] += dsig_field::Fp::ONE;
    assert!(verify(&params, &bad).is_err());
    // The bridge's counts are part of what the opening proves: an even change keeps every
    // parity, passes the `GF(2^320)` check and is caught by the linear form.
    let mut bad = proof.clone();
    let slot = bad.bridge.counts.iter().position(|&c| c + 2 <= 1 << params.bridge_l1).unwrap();
    bad.bridge.counts[slot] += 2;
    assert!(matches!(verify(&params, &bad), Err(WrapError::Opening(AkitaVerifyError::SumcheckFinalMismatch))));
    let mut bad = proof.clone();
    bad.bridge.counts[slot] += 1;
    assert_eq!(verify(&params, &bad), Err(WrapError::Bridge(BridgeError::Parity)));
}

/// Norm-bound violation: a final witness with one coefficient above `FINAL_MAX_ABS`.
#[test]
fn tooth_norm_bound_violation_is_rejected() {
    let params = WrapParams::new(INSTANCES).unwrap();
    let proof = prove(&params, &inputs(6));
    let bw = *default_schedule(params.akita.shape.labrador_witness_len(ColumnKind::Bit)).last().unwrap();
    let mut z = unpack_final_witness(&proof.opening.labrador.final_witness, bw).unwrap();
    z[0][0] = FINAL_MAX_ABS + 1;
    let mut bad = proof.clone();
    bad.opening.labrador.final_witness = {
        let mut out = vec![FINAL_SIGNED_BITS as u8];
        out.extend(pack_signed(&z, FINAL_SIGNED_BITS));
        out
    };
    // The 26-bit wire field holds values up to `2^25 - 1 > FINAL_MAX_ABS`, so the encoding is
    // well formed and it is the norm check that rejects.
    assert!((FINAL_MAX_ABS + 1) < 1 << (FINAL_SIGNED_BITS - 1));
    assert_eq!(
        verify(&params, &bad),
        Err(WrapError::Opening(AkitaVerifyError::Labrador(LabradorError::NormBound)))
    );
}

fn prove_v(params: &WrapParams, inputs: &[State]) -> WrappedProof {
    let mut t = BinTranscript::new(b"wrap-test");
    prove_wrapped(params, params.variant, inputs, &mut t, |_, _, _| Ok::<_, WrapError>((Vec::new(), ()))).unwrap().1
}

fn verify_v(params: &WrapParams, proof: &WrappedProof) -> Result<(), WrapError> {
    verify_wrapped(params, params.variant, proof, &mut BinTranscript::new(b"wrap-test"), no_extra)
}

/// The 12-layer checkpointed GKR: the transcript is half as long, the table has one more variable,
/// and a proof for one variant is not a proof for the other.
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
    // Half the layers, each one sumcheck variable longer: 52% at eight permutations.
    assert!(100 * sizes.gkr < 53 * gkr_proof_len(Variant::Keccak24, INSTANCES), "{} bytes", sizes.gkr);
    let bytes = proof.to_bytes(&half);
    assert_eq!(bytes.len(), sizes.total());
    let back = WrappedProof::from_bytes(&half, sizes.gkr, &bytes).unwrap();
    assert_eq!(back, proof);
    verify_v(&half, &back).unwrap();

    // Across variants: the shapes differ, and so do the transcripts.
    assert!(verify_v(&full, &proof).is_err());
    assert!(verify_v(&half, &prove_v(&full, &ins)).is_err());
    assert_eq!(
        verify_wrapped(&half, Variant::Keccak24, &proof, &mut BinTranscript::new(b"wrap-test"), no_extra),
        Err(WrapError::Shape)
    );
    assert!(WrapParams::for_variant(Variant::TurboShake12, INSTANCES, 4).is_none());

    // Parameters assembled by hand with the wrong layout for their variant are refused by both
    // sides rather than lifting the midpoint claims onto the input quarter.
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

/// The midpoint is committed and constrained: a table whose midpoint slot is not the state after
/// twelve rounds (one bit flipped) fails where the GKR's midpoint claims meet the table, although
/// the `Input || Output` half, which is all the wiring sees, is honest. The second half of the test
/// runs the same discharge with the midpoint claims left out and shows it accepts this table.
#[test]
fn tooth_a_wrong_midpoint_is_rejected() {
    use dsig_compress::{prove_batch, prove_bridge};
    use dsig_lattice_pcs::commit::commit_bits_packed;
    use dsig_lattice_pcs::prover::prove_open_linear;

    let params = WrapParams::checkpointed(INSTANCES).unwrap();
    let ins = inputs(10);
    let honest = prove_v(&params, &ins);
    // Rebuild the committed table and flip one midpoint bit (the third quarter of the table).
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
    let honest_state = commit_bits_packed(&params.akita, &table, [0u8; 32]);
    assert_eq!(honest_state.root, honest.root, "the test rebuilds the honest table");
    table[io + 3] ^= 1 << 5;

    let state = commit_bits_packed(&params.akita, &table, [0u8; 32]);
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
    // Input and output claims are true of the tampered table; a midpoint claim is not.
    let wrong: Vec<bool> = lifted.iter().map(|(z, v)| mle_eval_bits(&table, z) != *v).collect();
    assert!(wrong.iter().any(|&w| w));
    assert!(!wrong[0] && !wrong[3]);

    let (batch, point) = prove_batch(&table, &lifted, &mut t).unwrap();
    let (bridge, form) = prove_bridge(&table, &point, params.bridge_l1, &mut t).unwrap();
    let (_, opening) = prove_open_linear(&params.akita, &state, form.weights(), t.inner_mut());
    let forged = WrappedProof { root: state.root, gkr, batch, bridge, opening };
    assert!(matches!(verify_v(&params, &forged), Err(WrapError::Batch(_))));

    // The ablation: the same tampered table, discharged by a verifier that batches only the
    // input and output claims (the wrap's own steps, with the midpoint claims dropped), accepts.
    // So it is the midpoint claims in the batch that reject the table above.
    use dsig_compress::{verify_batch, verify_bridge};
    use dsig_lattice_pcs::params::ColumnKind;
    use dsig_lattice_pcs::verifier::verify_open_linear;
    let io_only: Vec<BinClaim> = vec![lifted[0].clone(), lifted[3].clone()];
    let mut pt = BinTranscript::new(b"wrap-test/ablation");
    let (batch, point) = prove_batch(&table, &io_only, &mut pt).unwrap();
    let (bridge, form) = prove_bridge(&table, &point, params.bridge_l1, &mut pt).unwrap();
    let (_, opening) = prove_open_linear(&params.akita, &state, form.weights(), pt.inner_mut());
    let mut vt = BinTranscript::new(b"wrap-test/ablation");
    let (vpoint, vvalue) = verify_batch(&io_only, &batch, &mut vt).unwrap();
    let vform = verify_bridge(&vpoint, vvalue, params.bridge_l1, &bridge, &mut vt).unwrap();
    verify_open_linear(&params.akita, &state.root, |z| vform.weight_at(z), vform.value, ColumnKind::Bit, None, &opening, vt.inner_mut())
        .unwrap();
}

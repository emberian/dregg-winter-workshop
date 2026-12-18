//! Lying-prover mutation tests on intermediate bitsliced GKR layers.

use dsig_binfield::BinTranscript;
use dsig_binfield::poly::mle_eval_bits;
use dsig_field::rng::SplitMix64;

use crate::layout::{STATE_BITS, Trace, Variant, boundary_words, round_constant};
use dsig_field::keccak::bitsliced;
use crate::prover::prove_trace;
use crate::verifier::{Boundary, verify};

fn states(count: usize, seed: u64) -> Vec<crate::State> {
    let mut rng = SplitMix64::new(seed);
    (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect()
}

/// Round `l`'s constant for the variants without segments.
fn rc_of(variant: Variant, l: usize) -> u64 {
    if variant == Variant::Keccak24 { dsig_field::keccak::RC[l - 1] } else { round_constant(l - 1, true) }
}

fn accepted(variant: Variant, count: usize, inputs: &[crate::State], trace: &Trace) -> bool {
    let proof = prove_trace(variant, b"test-boundary", trace, &mut BinTranscript::new(b"lie"));
    let Ok(claims) = verify(variant, count, b"test-boundary", &proof, &mut BinTranscript::new(b"lie")) else {
        return false;
    };
    let mut all_out = Vec::with_capacity(trace.total_halves);
    for blk_idx in 0..trace.blocks() {
        let layers = trace.layers_of(blk_idx);
        let take = (trace.total_halves - blk_idx * 64).min(64);
        all_out.extend(bitsliced::unpack(&layers[trace.rounds + 1], take));
    }
    let (mid, out) = if variant.mixed() { (&all_out[..count], &all_out[count..]) } else { (&all_out[..0], &all_out[..]) };
    let words = |b: Boundary| -> Vec<u64> {
        match b {
            Boundary::Input => boundary_words(inputs),
            Boundary::Midpoint => boundary_words(mid),
            Boundary::Output => boundary_words(out),
        }
    };
    claims.iter().all(|c| mle_eval_bits(&words(c.table), &c.point) == c.value)
}

#[test]
fn lying_about_one_layer_bit_is_caught() {
    for (variant, count) in [
        (Variant::TurboShake12, 16),
        (Variant::Keccak24, 16),
        (Variant::Keccak24Checkpointed, 8),
    ] {
        let inputs = states(count, 3);
        let (honest, _, _) = Trace::build(variant, &inputs);
        assert!(accepted(variant, count, &inputs, &honest), "{variant:?} control");
        let mut rng = SplitMix64::new(9);
        for layer in [1, honest.rounds / 2, honest.rounds] {
            let half = rng.next_u64() as usize % honest.total_halves;
            let j = rng.next_u64() as usize % STATE_BITS;
            let mut bad = Trace {
                rounds: honest.rounds,
                total_halves: honest.total_halves,
                layers: honest.layers.clone(),
                on_device: false,
                rcs: honest.rcs.clone(),
                stored: honest.stored,
            };
            bad.flip_bit(half, layer, j);
            assert!(!accepted(variant, count, &inputs, &bad), "{variant:?} layer {layer} isolated lie");

            // Propagating a corrupted bit from `layer >= 1` through `layer+1..=rounds` still
            // disagrees with `layer - 1`: the product polynomial the prover computes from
            // `layer - 1` does not project to the claim on `layer`, so `verify` itself rejects
            // at `Product { layer }`.
            if !variant.mixed() && layer < honest.rounds {
                let blk_idx = half / 64;
                let mask = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
                let mut a = *honest.state(blk_idx, layer);
                a[j] ^= 1u64 << (half % 64);
                bad = Trace { layers: honest.layers.clone(), rcs: honest.rcs.clone(), ..bad };
                bad.rerun_from(blk_idx, layer, a, |l| rc_of(variant, l), mask);
                let proof = prove_trace(variant, b"prop-boundary", &bad, &mut BinTranscript::new(b"prop"));
                assert_eq!(
                    verify(variant, count, b"prop-boundary", &proof, &mut BinTranscript::new(b"prop")),
                    Err(crate::verifier::GkrError::Product { layer })
                );
            }
        }
        // Flipping `layer 0` (a forged input state) and propagating all rounds passes GKR, and is
        // caught when discharging against the true boundary tables.
        if !variant.mixed() {
            let mut forged = Trace {
                rounds: honest.rounds,
                total_halves: honest.total_halves,
                layers: honest.layers.clone(),
                on_device: false,
                rcs: honest.rcs.clone(),
                stored: honest.stored,
            };
            let mask = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
            let mut a = *honest.state(0, 0);
            a[7] ^= 1;
            forged.rerun_from(0, 0, a, |l| rc_of(variant, l), mask);
            let (_, honest_outs, _) = Trace::build(variant, &inputs);
            let proof = prove_trace(variant, b"forged-in", &forged, &mut BinTranscript::new(b"forged"));
            let claims = verify(variant, count, b"forged-in", &proof, &mut BinTranscript::new(b"forged")).unwrap();
            let in_w = boundary_words(&inputs);
            let out_w = boundary_words(&honest_outs);
            let ok = claims.iter().all(|c| {
                let w = if c.table == Boundary::Input { &in_w } else { &out_w };
                mle_eval_bits(w, &c.point) == c.value
            });
            assert!(!ok, "{variant:?} forged input accepted against honest boundaries");
        }
    }
}

#[test]
fn prove_returns_exact_boundary_points_and_claims_without_verifier_replay() {
    for (variant, count) in [
        (Variant::TurboShake12, 8),
        (Variant::Keccak24, 8),
        (Variant::Keccak24Checkpointed, 4),
    ] {
        let inputs = states(count, 42);
        let mut pt = BinTranscript::new(b"direct-boundary");
        let (boundary, proof) = crate::prove(variant, b"stmt", &inputs, &mut pt);
        let mut vt = BinTranscript::new(b"direct-boundary");
        let verified = verify(variant, count, b"stmt", &proof, &mut vt).unwrap();
        assert_eq!(boundary.claims, verified, "{variant:?} claims mismatch");
        assert_eq!(boundary.top_point, verified[0].point, "{variant:?} top_point mismatch");
        assert_eq!(boundary.bottom_point, verified.last().unwrap().point, "{variant:?} bottom_point mismatch");
        assert_eq!(pt.challenge_ext(), vt.challenge_ext(), "{variant:?} post-GKR transcript mismatch");
    }
}

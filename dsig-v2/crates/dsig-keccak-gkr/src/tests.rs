//! Lying-prover mutation tests on intermediate bitsliced GKR layers.

use dsig_binfield::BinTranscript;
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::wire::COUNT_BYTES;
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

/// The batches whose proofs at `GF(2^320)` are pinned: every kernel's shape (one pack, packs with a
/// skip, the table rounds, the vector kernels' sizes) and the checkpointed variant.
const PINNED: [(Variant, usize, &str); 6] = [
    (Variant::TurboShake12, 1, "607648f1b872697e32749ae5833a5a67439c8db09e6ca75a8e06941e421a324c"),
    (Variant::Keccak24, 8, "5e50126a13b308fc7c4d8db75db6c42e18919a8504d2bb1907c1d9ece950e46a"),
    (Variant::TurboShake12, 64, "b70e0348bdd230b493bc44627c2355b9904a67245f4f8eb7998ec10e99241bd7"),
    (Variant::Keccak24, 512, "7c2c2c0608143c4f2d362b38a78d3e3a3b180ae931692e5e1bc24dbb4b3ba5de"),
    (Variant::TurboShake12, 2048, "53fc30b456dcfac736037e88611d83587657a5abd08aa524de8e740f41cb5fbd"),
    (Variant::Keccak24Checkpointed, 256, "2a0202fffd150db0d6c8b9f26c7ca344b7d32130e49c743f5e821384200c94dc"),
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The proof of a fixed batch at `GF(2^320)` is the one the prover wrote when it was written for
/// that field alone (its Keccak-256): the passes over the field's words are the same sums.
#[test]
fn the_proofs_at_320_bits_are_the_pinned_ones() {
    pinned::<dsig_binfield::BinExt>(PINNED.map(|(_, _, want)| want));
}

/// The proofs of [`PINNED`]'s batches at `GF(2^192)`, as the common passes write them: every machine
/// and every kernel writes these bytes.
#[test]
fn the_proofs_at_192_bits_are_the_pinned_ones() {
    pinned::<dsig_binfield::BinExt192>(PINNED_192);
}

const PINNED_192: [&str; 6] = [
    "cc50eb94ddf120a34caa03aa76baa136e56176719ce4118b178f54354087ebb6",
    "9dbf3549d90df40628c03e09f9e2d306a1020f9bdd12ebdf77b149a2c1f1de56",
    "29d9240fc9e3f1bba3e6a6880f6b943d5c5ac7b01cf479a698a3caafd7667e82",
    "059e1b0c5836ad3c735eb5d4a09cecfb97fc1ea8bae42c51154f8f4c220ca07d",
    "507f8a48579941ad0d0c1b33ebfcb2d2edeee26b7bfd96a35f885e809a26b3ef",
    "2ab8b2f8521d0779b01327afbadb212b304600a23d6f17d01d0f3a9c5edbc73a",
];

fn pinned<E: crate::GkrField>(want: [&str; 6]) {
    let got = PINNED.map(|(variant, count, _)| {
        let inputs = states(count, 7);
        let (_, proof) = crate::prove_in::<E>(variant, b"pinned", &inputs, &mut BinTranscript::new(b"pinned"));
        hex(&dsig_field::keccak::keccak256(&proof.to_bytes()))
    });
    assert_eq!(got, want);
}

/// The whole proof over either field with the vector kernels and with the common passes, at every
/// shape: the same bytes, the same claims.
#[test]
fn the_vector_kernels_write_the_common_passes_proof() {
    use dsig_binfield::{BinExt, BinExt192};
    fn both<E: crate::GkrField>(variant: Variant, count: usize) {
        let inputs = states(count, 23 + count as u64);
        let (kernels, common) = crate::field::portable::both(|| {
            let (boundary, proof) = crate::prove_in::<E>(variant, b"kernels", &inputs, &mut BinTranscript::new(b"kernels"));
            (proof.to_bytes(), boundary.claims)
        });
        assert!(kernels == common, "{} {variant:?} x{count}", core::any::type_name::<E>());
    }
    for (variant, count, _) in PINNED {
        both::<BinExt192>(variant, count);
        both::<BinExt>(variant, count);
    }
}

/// The boundary tables of `inputs` under `variant`: the inputs, the midpoints and the outputs.
fn tables(variant: Variant, inputs: &[crate::State]) -> impl Fn(Boundary) -> Vec<u64> {
    let (_, outputs, midpoints) = Trace::build(variant, inputs);
    let m = if midpoints.is_empty() { Vec::new() } else { boundary_words(&midpoints) };
    let (i, o) = (boundary_words(inputs), boundary_words(&outputs));
    move |b| match b {
        Boundary::Input => i.clone(),
        Boundary::Midpoint => m.clone(),
        Boundary::Output => o.clone(),
    }
}

/// A batch proved and verified over `E`: the claims are the prover's and hold of the tables, the
/// proof decodes from its bytes, both transcripts end alike, a changed message is refused or
/// leaves a claim the tables do not meet, and so does a table with one bit changed. Returns the
/// proof's bytes.
fn runs_over<E: crate::GkrField>(variant: Variant, count: usize) -> usize {
    use crate::proof::GkrProof;
    let inputs = states(count, 11 + count as u64);
    let words = tables(variant, &inputs);
    let name = core::any::type_name::<E>();
    let mut pt = BinTranscript::new(b"either-field");
    let (boundary, proof) = crate::prove_in::<E>(variant, b"stmt", &inputs, &mut pt);
    let bytes = proof.to_bytes();
    assert_eq!(GkrProof::<E>::decode(&bytes).as_ref(), Some(&proof), "{name} {variant:?} x{count}: decode");
    assert_eq!(bytes.len(), 2 * COUNT_BYTES + E::BYTES * proof.element_count(), "{name} {variant:?} x{count}: bytes");
    assert!(GkrProof::<E>::decode(&bytes[..bytes.len() - 1]).is_none());
    let mut vt = BinTranscript::new(b"either-field");
    let claims = crate::verify_in(variant, count, b"stmt", &proof, &mut vt).unwrap_or_else(|e| panic!("{name} {variant:?} x{count}: {e:?}"));
    assert_eq!(claims, boundary.claims, "{name} {variant:?} x{count}: claims");
    assert_eq!(pt.challenge_field::<E>(), vt.challenge_field::<E>(), "{name} {variant:?} x{count}: transcripts");
    let holds = |claims: &[crate::BoundaryClaim<E, E>], words: &dyn Fn(Boundary) -> Vec<u64>| {
        claims.iter().all(|c| mle_eval_bits(&words(c.table), &c.point) == c.value)
    };
    assert!(holds(&claims, &words), "{name} {variant:?} x{count}: the claims hold of the tables");
    // One output bit changed: a claim on that table fails.
    let flipped = |b: Boundary| {
        let mut w = words(b);
        if b == Boundary::Output {
            w[3] ^= 1 << 17;
        }
        w
    };
    assert!(!holds(&claims, &flipped), "{name} {variant:?} x{count}: a changed output bit");
    // Each kind of message changed in turn.
    let one = E::ONE;
    let changes: [(&str, &dyn Fn(&mut GkrProof<E>)); 6] = [
        ("top", &|p| p.top[0] ^= one),
        ("a layer's packs or positions", &|p| {
            let l = &mut p.layers[1];
            match l.packs.first_mut() {
                Some(x) => *x ^= one,
                None => l.positions[0] ^= one,
            }
        }),
        ("a layer's positions", &|p| p.layers[0].positions[4] ^= one),
        ("a layer's values", &|p| p.layers.last_mut().unwrap().values[2] ^= one),
        ("the input rounds", &|p| p.bottom[1] ^= one),
        ("the value below", &|p| p.below[0] ^= one),
    ];
    for (what, change) in changes {
        let mut bad = proof.clone();
        change(&mut bad);
        let accepted = crate::verify_in(variant, count, b"stmt", &bad, &mut BinTranscript::new(b"either-field")).is_ok_and(|c| holds(&c, &words));
        assert!(!accepted, "{name} {variant:?} x{count}: {what} changed");
    }
    // Another statement, another proof.
    assert!(crate::verify_in(variant, count, b"other", &proof, &mut BinTranscript::new(b"either-field")).is_ok_and(|c| holds(&c, &words)).eq(&false));
    bytes.len()
}

/// The protocol over `GF(2^192)` as over `GF(2^320)`, on every shape the passes take: one pack,
/// packs with a skip, table rounds (one and several, the two-rounds-a-pass tail), and the
/// checkpointed variant's two segments. The proof at three words an element is three fifths of the
/// one at five.
#[test]
fn the_gkr_runs_over_192_bits_as_over_320() {
    use dsig_binfield::{BinExt, BinExt192};
    for (variant, count) in [
        (Variant::TurboShake12, 1),
        (Variant::Keccak24, 2),
        (Variant::TurboShake12, 16),
        (Variant::Keccak24, 64),
        (Variant::TurboShake12, 512),
        (Variant::Keccak24, 2048),
        (Variant::Keccak24Checkpointed, 4),
        (Variant::Keccak24Checkpointed, 256),
    ] {
        let (wide, narrow) = (runs_over::<BinExt>(variant, count), runs_over::<BinExt192>(variant, count));
        assert_eq!(5 * (narrow - 2 * COUNT_BYTES), 3 * (wide - 2 * COUNT_BYTES), "{variant:?} x{count}");
    }
}

/// A batch padded with permutations of the zero state, over `GF(2^192)`: the pad block stands for
/// every block after the live ones in each pass.
#[test]
fn a_padded_batch_over_192_bits() {
    use dsig_binfield::BinExt192;
    let (variant, live, total) = (Variant::TurboShake12, 70, 1024);
    let inputs = states(live, 5);
    let mut all = inputs.clone();
    all.resize(total, [0u64; 25]);
    let (trace, _, _) = Trace::build_padded(variant, &inputs, total);
    let mut pt = BinTranscript::new(b"padded");
    let (proof, _, _) = crate::prover::prove_trace_inner::<BinExt192>(variant, b"stmt", &trace, None, &mut pt);
    // The proof of the padded batch is the proof of the batch with its pads written out.
    let (_, whole) = crate::prove_in::<BinExt192>(variant, b"stmt", &all, &mut BinTranscript::new(b"padded"));
    assert_eq!(proof, whole);
    let words = tables(variant, &all);
    let claims = crate::verify_in(variant, total, b"stmt", &proof, &mut BinTranscript::new(b"padded")).unwrap();
    assert!(claims.iter().all(|c| mle_eval_bits(&words(c.table), &c.point) == c.value));
}

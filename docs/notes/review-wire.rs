//! Shape and continuation checks for the packed Keccak GKR verifier.
//! Verifier boundary claims still require their own authenticated openings.
use dsig_keccak_gkr::{
    BinExt, BinTranscript, GkrProof, State, Variant, collect_deferred_advice, prove, verify,
    verify_deferred,
};

fn main() {
    let mut cases = 0;
    for n in [1, 2, 8, 16, 32] {
        let inputs: Vec<State> = (0..n)
            .map(|i| {
                std::array::from_fn(|j| ((i * 25 + j + 1) as u64).wrapping_mul(0x9e3779b97f4a7c15))
            })
            .collect();
        for variant in [
            Variant::TurboShake12,
            Variant::Keccak24,
            Variant::Keccak24Checkpointed,
        ] {
            let start = || BinTranscript::new(b"dregg/shape-probe/v1");
            let tag = b"review/ordered-input";
            let mut producer = start();
            let (_, proof) = prove(variant, tag, &inputs, &mut producer);
            let bytes = proof.to_bytes();
            let decoded = GkrProof::from_bytes(&bytes).unwrap();
            assert_eq!(decoded.to_bytes(), bytes);
            let mut eager = start();
            let claims = verify(variant, n, tag, &decoded, &mut eager).unwrap();
            let mut collector = start();
            let (reported, advice) =
                collect_deferred_advice(variant, n, tag, &decoded, &mut collector).unwrap();
            let mut deferred = start();
            let (received, owed) =
                verify_deferred(variant, n, tag, &decoded, &advice, &mut deferred).unwrap();
            assert_eq!(claims, reported);
            assert_eq!(claims, received);
            assert_eq!(owed.linear_claims.len(), 3 * variant.gkr_rounds());
            let next = producer.challenge_bytes32();
            for transcript in [&mut eager, &mut collector, &mut deferred] {
                assert_eq!(transcript.challenge_bytes32(), next, "{variant:?} size {n}");
            }
            let mut changed = advice;
            changed.input_linear[0] ^= BinExt::ONE;
            assert!(verify_deferred(variant, n, tag, &decoded, &changed, &mut start()).is_err());
            println!(
                "{variant:?}, {n} instances, {} B, {} linear claims",
                bytes.len(),
                owed.linear_claims.len()
            );
            cases += 1;
        }
    }
    println!("{cases} shapes passed");
}

//! What a recursion over the inner `Keccak-GKR` would have to prove: the operations its verifier
//! performs and the transcript it absorbs, for both variants the wrap supports.
//!
//! `cargo run --release -p dsig-compress --features opcount --example gkr_verifier_ops [log2 B ...]`

use dsig_binfield::BinTranscript;
use dsig_compress::wrap::gkr_proof_len;
use dsig_field::keccak::State;
use dsig_field::opcount::{ENABLED, OPS, snapshot};
use dsig_keccak_gkr::Variant;

fn main() {
    assert!(ENABLED, "build with --features opcount");
    let logs: Vec<usize> = std::env::args().skip(1).filter_map(|s| s.parse().ok()).collect();
    let logs = if logs.is_empty() { vec![8, 10] } else { logs };
    for log_b in logs {
        let mut x = 0x9e37_79b9_7f4a_7c15u64 ^ log_b as u64;
        let inputs: Vec<State> = (0..1usize << log_b)
            .map(|_| {
                core::array::from_fn(|_| {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    x
                })
            })
            .collect();
        for variant in [Variant::Keccak24, Variant::Keccak24Checkpointed] {
            let (_, proof) = dsig_keccak_gkr::prove(variant, b"ops", &inputs, &mut BinTranscript::new(b"ops"));
            let before = snapshot();
            let claims = dsig_keccak_gkr::verify(variant, inputs.len(), b"ops", &proof, &mut BinTranscript::new(b"ops")).unwrap();
            let after = snapshot();
            let counts: Vec<String> = OPS.iter().zip(before.iter().zip(after)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect();
            println!(
                "2^{log_b} {variant:?}: proof {} B, {} claims; {}",
                gkr_proof_len(variant, inputs.len()),
                claims.len(),
                counts.join(" ")
            );
        }
    }
}

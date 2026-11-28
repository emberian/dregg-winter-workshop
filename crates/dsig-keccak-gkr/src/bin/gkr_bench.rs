//! Prove/verify timings of the binary-tower batched Keccak GKR (and optional `pcs` committed mode).

use std::time::Instant;

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{State, Variant, prove, prove_committed, verify, verify_committed};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let committed = args.iter().any(|a| a == "committed");
    let sizes: Vec<usize> = args.iter().filter_map(|a| a.parse().ok()).collect();
    let sizes = if sizes.is_empty() { vec![64, 512, 4096, 16384, 262144] } else { sizes };

    println!("threads {}", dsig_field::par::threads());
    println!("{:<18} {:>8} {:>11} {:>10} {:>11} {:>13}", "variant", "B", "prove ms", "verify ms", "proof KiB", "perms/s");
    for variant in [Variant::TurboShake12, Variant::Keccak24] {
        for &b in &sizes {
            let mut rng = SplitMix64::new(b as u64);
            let inputs: Vec<State> = (0..b).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            if committed {
                let t = Instant::now();
                let (_, proof) = prove_committed(variant, &inputs, BinTarget::Qrom128, &mut BinTranscript::new(b"bench")).unwrap();
                let prove_s = t.elapsed().as_secs_f64();
                let bytes = proof.to_bytes();
                let t = Instant::now();
                verify_committed(variant, b, &proof.commitment, &proof, &mut BinTranscript::new(b"bench")).expect("verifies");
                let verify_s = t.elapsed().as_secs_f64();
                println!(
                    "{:<18} {:>8} {:>11.1} {:>10.2} {:>11.1} {:>13.0}",
                    format!("{variant:?}+PCS"),
                    b,
                    prove_s * 1e3,
                    verify_s * 1e3,
                    bytes.len() as f64 / 1024.0,
                    b as f64 / prove_s
                );
            } else {
                let t = Instant::now();
                let (_, proof) = prove(variant, b"bench-boundary", &inputs, &mut BinTranscript::new(b"bench"));
                let prove_s = t.elapsed().as_secs_f64();
                let t = Instant::now();
                let _ = verify(variant, b, b"bench-boundary", &proof, &mut BinTranscript::new(b"bench")).expect("verifies");
                let verify_s = t.elapsed().as_secs_f64();
                println!(
                    "{:<18} {:>8} {:>11.1} {:>10.2} {:>11.1} {:>13.0}",
                    format!("{variant:?}"),
                    b,
                    prove_s * 1e3,
                    verify_s * 1e3,
                    proof.proof_size_bytes() as f64 / 1024.0,
                    b as f64 / prove_s
                );
            }
        }
    }
}

//! Prover and verifier time of the dark batch auction's validity proof, separately, at the test
//! size and the bench sizes: `cargo run --release --example bench_dark_fba -- [reps] [N...]`.
use dsig_dark_coord::dark_fba::{Custodian, Order, evaluate, prove, submit, verify};
use dsig_field::rng::XofRng;
use std::{array, time::Instant};

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).filter_map(|s| s.parse().ok()).collect();
    let reps = args.first().copied().unwrap_or(3);
    let sizes = if args.len() > 1 { args[1..].to_vec() } else { vec![3, 64, 256] };
    let mut rng = XofRng::from_seed([5; 32]);
    for n in sizes {
        let epoch = [2026, n as u64];
        let mut manifest = Vec::with_capacity(n);
        let mut custodians: [Custodian; 3] = array::from_fn(|i| Custodian::new(i).unwrap());
        for i in 0..n {
            let order = Order {
                buy: i % 2 == 0,
                tick: ((i * 29 + i / 64) % 64) as u8,
                quantity: (1 + (i * 17) % 31) as u16,
            };
            let (root, packets, _) = submit(epoch, i, order, &mut rng).unwrap();
            for (c, p) in custodians.iter_mut().zip(packets) {
                c.ingest(epoch, &root, p).unwrap();
            }
            manifest.push(root);
        }
        let candidate = evaluate(epoch, custodians.each_ref(), &mut rng).unwrap();
        for _ in 0..reps {
            let start = Instant::now();
            let proof = prove(&manifest, &candidate, &mut rng).unwrap();
            let prove_s = start.elapsed().as_secs_f64();
            let start = Instant::now();
            verify(epoch, &manifest, &candidate.public, &proof).unwrap();
            println!(
                "N={n} prove_s={prove_s:.3} verify_s={:.3} payload_bytes={}",
                start.elapsed().as_secs_f64(),
                proof.validity.payload_bytes()
            );
        }
    }
}

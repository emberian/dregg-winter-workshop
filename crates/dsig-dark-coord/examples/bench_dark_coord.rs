//! Deterministic fixture; all proof repetitions run with fresh OS coins.
//! Two-pass verification trades prover time for bounded resident memory.
use dsig_dark_coord::dark_fba::{Custodian, Order, evaluate, prove_verify_streamed, submit};
use dsig_field::rng::XofRng;
use std::{array, time::Instant};

fn main() {
    let mut coins = XofRng::from_os().expect("OS entropy");
    for n in [64, 256, 1024] {
        let epoch = [2026, n as u64];
        let mut manifest = Vec::with_capacity(n);
        let mut custodians: [Custodian; 3] = array::from_fn(|i| Custodian::new(i).unwrap());
        let mut submit_time = std::time::Duration::ZERO;
        let mut local = std::time::Duration::ZERO;
        for i in 0..n {
            let start = Instant::now();
            let order = Order {
                buy: i % 2 == 0,
                tick: ((i * 29 + i / 64) % 64) as u8,
                quantity: (1 + (i * 17) % 31) as u16,
            };
            let (root, packets, _) = submit(epoch, i, order, &mut coins).unwrap();
            submit_time += start.elapsed();
            let start = Instant::now();
            for (c, p) in custodians.iter_mut().zip(packets) {
                c.ingest(epoch, &root, p).unwrap();
            }
            local += start.elapsed();
            manifest.push(root);
        }
        let start = Instant::now();
        let candidate = evaluate(epoch, custodians.each_ref(), &mut coins).unwrap();
        println!(
            "N={n} K=64 submit_ms={:.1} local_ingest_ms={:.1} mpc_ms={:.1} tick={} volume={} admission_AND={} crossing_AND={} settlement_AND={} local_reduce_wire_bytes=0",
            submit_time.as_secs_f64() * 1000.,
            local.as_secs_f64() * 1000.,
            start.elapsed().as_secs_f64() * 1000.,
            candidate.public.outcome.tick,
            candidate.public.outcome.volume,
            candidate.admission_and_gates,
            candidate.crossing_and_gates,
            candidate.settlement_and_gates
        );
        let start = Instant::now();
        let bytes = prove_verify_streamed(epoch, &manifest, &candidate, &mut coins).unwrap();
        println!(
            "N={n} verified=true prove_and_verify_s={:.3} proof_payload_bytes={bytes}",
            start.elapsed().as_secs_f64()
        );
    }
}

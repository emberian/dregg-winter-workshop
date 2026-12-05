//! The batch auction's MPC with and without verification of every multiplication against one
//! actively deviating custodian: `cargo run --release --example bench_fba_active -- [N...]`.
use dsig_dark_coord::dark_fba::{Custodian, Order, evaluate, evaluate_active, submit};
use dsig_field::rng::XofRng;
use std::{array, time::Instant};

fn main() {
    let sizes: Vec<usize> = std::env::args().skip(1).filter_map(|s| s.parse().ok()).collect();
    let sizes = if sizes.is_empty() { vec![64, 256, 1024] } else { sizes };
    let mut rng = XofRng::from_seed([5; 32]);
    for n in sizes {
        let epoch = [2026, n as u64];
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
        }
        for (mode, active) in [("semi-honest", false), ("active", true)] {
            let start = Instant::now();
            let c = if active {
                evaluate_active(epoch, custodians.each_ref(), &mut rng)
            } else {
                evaluate(epoch, custodians.each_ref(), &mut rng)
            }
            .unwrap();
            let gates = c.admission_and_gates + c.crossing_and_gates + c.settlement_and_gates;
            println!(
                "N={n} mode={mode} mpc_ms={:.1} tick={} volume={} multiplications={gates}",
                start.elapsed().as_secs_f64() * 1000.,
                c.public.outcome.tick,
                c.public.outcome.volume,
            );
        }
    }
}

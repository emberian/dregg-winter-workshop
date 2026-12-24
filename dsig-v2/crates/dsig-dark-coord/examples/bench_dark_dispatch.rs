//! Prover and verifier time of a dispatch, for each shape whose circuits there are: `bench_dark_dispatch [providers]`.
use dsig_binfield::BinZkProfile;
use dsig_dark_coord::dark_dispatch::{Committee, Custodian, Limits, Market, Payee, Plant, Provider, Shape, collect, verify};
use dsig_field::rng::XofRng;
use std::time::Instant;

fn main() {
    let n: u16 = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(4);
    let (profile, mut rng) = (BinZkProfile::Everyday80, XofRng::from_seed([11; 32]));
    for (periods, buses, threshold, seats) in [(3, 2, 2, 3), (4, 3, 2, 3), (4, 3, 3, 5), (24, 3, 2, 3)] {
        let (shape, committee) = (Shape { periods, buses }, Committee { threshold, seats });
        let mut m = Market { shape, epoch: [4, 7], prices: vec![9; shape.cells()], demand: vec![0; shape.cells()], epsilon: u32::MAX, asset: [1; 32] };
        // Everybody runs at level 1.
        (0..n).for_each(|i| (0..usize::from(periods)).for_each(|t| m.demand[t * usize::from(buses) + usize::from(i % buses)] += 1));
        let mut custodians: Vec<_> = (0..threshold).map(|s| Custodian::new(s, committee, shape).unwrap()).collect();
        let (mut plants, mut plans, mut plan_s, mut bytes) = (vec![], vec![], 0.0, 0);
        for i in 0..n {
            let v = Plant::limited(i % buses, 0, Limits { minimum: 1, capacity: 4, up: 2, down: 2 }, (1 << periods) - 1, [4, 8, 15, 22]);
            let (p, d) = Provider::enroll(shape, m.epoch, i.into(), v, &mut rng).unwrap();
            let start = Instant::now();
            let (c, packets, _) = p.certify(&m, committee, Some(&vec![1; periods.into()]), Payee { owner: [1; 32], salt: [i as u8; 24] }, profile, &mut rng).unwrap();
            plan_s += start.elapsed().as_secs_f64();
            bytes += c.proof.byte_len();
            custodians.iter_mut().zip(packets).for_each(|(k, p)| k.ingest(&c, p).unwrap());
            plants.push(d);
            plans.push(c);
        }
        let start = Instant::now();
        let answers: Vec<_> = custodians.iter().flat_map(|k| k.holds().into_iter().map(|a| (k, a)).collect::<Vec<_>>()).map(|(k, a)| (a, k.answer(&m, &plans, a, profile, &mut rng).unwrap())).collect();
        let (sums, sum_s) = (answers.len(), start.elapsed().as_secs_f64());
        let balance = collect(&m, committee, &plans, answers, profile).unwrap();
        let start = Instant::now();
        verify(&m, committee, &plants, &plans, &balance, profile).unwrap();
        println!(
            "{periods}x{buses} {threshold}of{seats} providers={n} plan_s={:.3} plan_bytes={} sum_s={:.3} sum_bytes={} verify_s={:.3}",
            plan_s / f64::from(n), bytes / usize::from(n), sum_s / sums as f64, balance.0[0].proof.byte_len(), start.elapsed().as_secs_f64()
        );
    }
}

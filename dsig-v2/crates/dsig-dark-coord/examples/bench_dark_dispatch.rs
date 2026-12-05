//! Prover and verifier time of the dark-dispatch relations at the emitted shape (two providers):
//! each provider's local certificate, and the aggregate balance proof.
use dsig_dark_coord::dark_dispatch::{
    DispatchCustodian, Market, Plant, Provider, certify_balance, verify,
};
use dsig_field::rng::XofRng;
use std::{array, time::Instant};

fn main() {
    let reps: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(3);
    let mut rng = XofRng::from_seed([11; 32]);
    let m = Market { epoch: [4, 7], prices: [[3, -4]; 3], demand: [[1, 0], [0, 1], [1, 0]], epsilon: 10 };
    for _ in 0..reps {
        let mut locals = vec![];
        let mut roots = vec![];
        let mut parties: [DispatchCustodian; 3] = array::from_fn(|_| Default::default());
        let mut local_prove = 0.0;
        for (slot, q) in [[1, 0, 1], [0, 1, 0]].into_iter().enumerate() {
            let g = Plant {
                bus: slot as u8,
                minimum: 1,
                capacity: 4,
                up: 2,
                down: 2,
                initial: 0,
                available: [true; 3],
                first_width: 2,
                marginal: [4, 7],
            };
            let (p, root) = Provider::enroll(m.epoch, slot, g, &mut rng).unwrap();
            let start = Instant::now();
            let (local, packets) = p.certify(&m, root, Some(q), &mut rng).unwrap();
            local_prove += start.elapsed().as_secs_f64();
            for (c, packet) in parties.iter_mut().zip(packets) {
                c.ingest(packet);
            }
            locals.push(local);
            roots.push(root);
        }
        let start = Instant::now();
        let proof = certify_balance(&m, &locals, parties.each_ref(), &mut rng).unwrap();
        let balance_prove = start.elapsed().as_secs_f64();
        let start = Instant::now();
        verify(&m, &roots, &locals, &proof).unwrap();
        let verify_all = start.elapsed().as_secs_f64();
        println!(
            "local_prove_2_s={local_prove:.3} balance_prove_s={balance_prove:.3} verify_2_local_and_balance_s={verify_all:.3}"
        );
    }
}

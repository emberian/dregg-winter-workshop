//! Benchmark of `Ring71` outer-committed `LaBRADOR` + exact-`l_2` tail ([`dsig_lattice_pcs::outer_lab`]).
//!
//! `RUSTFLAGS='-C target-cpu=native' cargo run --release -p dsig-lattice-pcs --example bench_lab_rings`

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::outer_lab::{
    OuterLabCrs, OuterLabPlan, prove_outer_lab, verify_outer_lab,
};
use dsig_lattice_pcs::ring71::{Ring71Coeff, Ring71Ntt, SecurityTier, dot71};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn bench_outer_lab71(n0: usize, bound: i64) {
    let mut rng = SplitMix64::new(n0 as u64);
    let w: Vec<Ring71Coeff> = (0..n0)
        .map(|_| {
            Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound
            }))
        })
        .collect();
    let in_sq: u128 = w.iter().flat_map(|e| e.centered()).map(|v| (v as i128 * v as i128) as u128).sum();
    let plan = OuterLabPlan::build_for_tier(n0, in_sq, SecurityTier::Everyday80).unwrap();
    let crs = OuterLabCrs::setup(&plan, [6; 32]);
    let mut xr = XofRng::from_seed([7; 32]);
    let lane: Vec<Ring71Ntt> =
        (0..n0).map(|_| Ring71Coeff(core::array::from_fn(|_| xr.fp())).to_ntt()).collect();
    let w_ntt: Vec<Ring71Ntt> = w.iter().map(Ring71Coeff::to_ntt).collect();
    let rhs = dot71(&lane, &w_ntt);
    let t0 = Instant::now();
    let proof = prove_outer_lab(&crs, &plan, &mut Transcript::new(b"bench"), w, lane.clone(), rhs, None).unwrap();
    let p_ms = ms(t0);
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        verify_outer_lab(&crs, &plan, &mut Transcript::new(b"bench"), lane.clone(), rhs, &proof, None).unwrap();
        best = best.min(ms(t0));
    }
    println!(
        "olab Phi_71 n0={n0:5}: {} rounds, proof {:.1} KiB, prove {p_ms:.0} ms, verify {best:.1} ms",
        plan.rounds.len(),
        proof.wire_bytes() as f64 / 1024.0
    );
}

fn main() {
    println!("threads={}", dsig_field::par::threads());
    for (n0, bound) in [(2425, 1i64 << 10), (4850, 1i64 << 10)] {
        bench_outer_lab71(n0, bound);
    }
}

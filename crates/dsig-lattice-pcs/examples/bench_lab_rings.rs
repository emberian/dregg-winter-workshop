//! Benchmark of `Ring71` commit-and-fold engines: [`dsig_lattice_pcs::lab`],
//! [`dsig_lattice_pcs::tail`] (`Tail::l2`), and [`dsig_lattice_pcs::outer_lab`]
//! (outer-committed LaBRADOR + exact-`l_2` tail).
//!
//! `RUSTFLAGS='-C target-cpu=native' cargo run --release -p dsig-lattice-pcs --example bench_lab_rings`

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::lab::{self, Crs, LabRing, Ring71};
use dsig_lattice_pcs::outer_lab::{
    OuterLabCrs, OuterLabPlan, prove_outer_lab, verify_outer_lab,
};
use dsig_lattice_pcs::ring71::{DEG71, Ring71Coeff, Ring71Ntt, dot71};
use dsig_lattice_pcs::tail::{self, Tail};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn bench_lab71(n0: usize) {
    let mut rng = SplitMix64::new(n0 as u64);
    let crs: Crs<Ring71> = Crs::setup(n0.div_ceil(Ring71::ARITY), [2; 32]);
    let bound = 1i64 << 14;
    let w: Vec<Ring71> = (0..n0)
        .map(|_| Ring71::from_signed(&(0..DEG71).map(|_| (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound).collect::<Vec<_>>()))
        .collect();
    let mut xr = XofRng::from_seed([3; 32]);
    let lanes: Vec<Vec<Ring71>> = (0..Ring71::LANES).map(|_| (0..n0).map(|_| Ring71::random(&mut xr)).collect()).collect();
    let rhs: Vec<Ring71> = lanes.iter().map(|l| Ring71::dot(l, &w)).collect();
    let t0 = Instant::now();
    let mut tr = Transcript::new(b"bench");
    let c = lab::commit(&crs, &mut tr, &w);
    let proof = lab::prove(&crs, &mut tr, c, lanes.clone(), rhs.clone());
    let p_ms = ms(t0);
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        let mut tr = Transcript::new(b"bench");
        lab::absorb_commit(&mut tr, n0, &proof).unwrap();
        lab::verify(&crs, &mut tr, lanes.clone(), rhs.clone(), &proof).unwrap();
        best = best.min(ms(t0));
    }
    println!(
        "lab  Phi_71 n0={n0:5}: {} rounds, proof {:.1} KiB, prove {p_ms:.0} ms, verify {best:.1} ms",
        proof.rounds.len(),
        proof.wire_bytes() as f64 / 1024.0
    );
}

fn bench_tail71(n0: usize, t: Tail) {
    let mut rng = SplitMix64::new(n0 as u64);
    let crs = tail::setup_crs::<Ring71>(tail::crs_width::<Ring71>(n0, t), tail::crs_rows::<Ring71>(n0, t), [4; 32]);
    let half = 1u64 << (Ring71::DIGIT_BITS - 1);
    let w: Vec<Ring71> = (0..n0)
        .map(|_| Ring71::from_signed(&(0..DEG71).map(|_| (rng.next_u64() % (2 * half + 1)) as i64 - half as i64).collect::<Vec<_>>()))
        .collect();
    let mut xr = XofRng::from_seed([5; 32]);
    let lanes: Vec<Vec<Ring71>> = (0..Ring71::LANES).map(|_| (0..n0).map(|_| Ring71::random(&mut xr)).collect()).collect();
    let rhs: Vec<Ring71> = lanes.iter().map(|l| Ring71::dot(l, &w)).collect();
    let t0 = Instant::now();
    let mut tr = Transcript::new(b"bench");
    let c = tail::commit(&crs, &mut tr, &w, t);
    let proof = tail::prove(&crs, &mut tr, c, lanes.clone(), rhs.clone()).expect("honest prover");
    let p_ms = ms(t0);
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        let mut tr = Transcript::new(b"bench");
        tail::absorb_commit(&mut tr, n0, t, &proof).unwrap();
        tail::verify(&crs, &mut tr, t, lanes.clone(), rhs.clone(), &proof).unwrap();
        best = best.min(ms(t0));
    }
    println!(
        "tail Phi_71 n0={n0:5} R={}: {} rounds, proof {:.1} KiB, prove {p_ms:.0} ms, verify {best:.1} ms",
        t.folds,
        proof.rounds.len(),
        proof.wire_bytes() as f64 / 1024.0
    );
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
    let plan = OuterLabPlan::build(n0, in_sq).unwrap();
    let crs = OuterLabCrs::setup(&plan, [6; 32]);
    let mut xr = XofRng::from_seed([7; 32]);
    let lane: Vec<Ring71Ntt> =
        (0..n0).map(|_| Ring71Coeff(core::array::from_fn(|_| xr.fp())).to_ntt()).collect();
    let w_ntt: Vec<Ring71Ntt> = w.iter().map(Ring71Coeff::to_ntt).collect();
    let rhs = dot71(&lane, &w_ntt);
    let t0 = Instant::now();
    let proof = prove_outer_lab(&crs, &plan, &mut Transcript::new(b"bench"), w, lane.clone(), rhs).unwrap();
    let p_ms = ms(t0);
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        verify_outer_lab(&crs, &plan, &mut Transcript::new(b"bench"), lane.clone(), rhs, &proof).unwrap();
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
    bench_lab71(2425);
    for t in [Tail::l2(2), Tail::l2(3)] {
        bench_tail71(2425, t);
    }
    bench_outer_lab71(2575, 64);
}

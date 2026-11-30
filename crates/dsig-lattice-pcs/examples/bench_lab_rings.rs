//! The LaBRADOR commit-and-fold over the shipped ring (`X^64 + 1`, `labrador.rs`) and over the
//! `Phi_71` field (`lab.rs`), on random relations of the witness lengths an Akita opening of a
//! 2^20-bit bit column needs in each design (6444 and 2425 ring elements, `notes/compress.md`),
//! and on equal lengths. Prints proof bytes and prove / verify times; then the exact-l2 tail
//! (`tail.rs`) with `R = 0` (the shipped schedule through the tail engine) and `R = 2, 3, 4` folds
//! over both rings, with each plan's rounds, widths and ranks.
//!
//! `RUSTFLAGS='-C target-cpu=native' cargo run --release -p dsig-lattice-pcs --example bench_lab_rings`

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::lab::{self, Crs, LabRing, Ring71};
use dsig_lattice_pcs::labrador::{LAB_ARITY, LIN_LANES, LabradorCrs, absorb_labrador_commit, labrador_commit, prove_labrador, verify_labrador};
use dsig_lattice_pcs::ring64::{Ring64Coeff, Ring64Ntt, dot_ring_ntt};
use dsig_lattice_pcs::lab_ring64::Ring64;
use dsig_lattice_pcs::ring71::DEG71;
use dsig_lattice_pcs::tail::{self, Tail, TailRing};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn ring64(n0: usize) {
    let mut rng = SplitMix64::new(n0 as u64);
    let crs = LabradorCrs::setup(n0.div_ceil(LAB_ARITY), [1; 32]);
    let w: Vec<Ring64Coeff> = (0..n0)
        .map(|_| Ring64Coeff::from_signed(core::array::from_fn(|_| (rng.next_u64() % 2049) as i64 - 1024)))
        .collect();
    let lanes: [Vec<Ring64Ntt>; LIN_LANES] = core::array::from_fn(|_| (0..n0).map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp()))).collect());
    let wn: Vec<Ring64Ntt> = w.iter().map(Ring64Coeff::to_ntt).collect();
    let rhs: [Ring64Ntt; LIN_LANES] = core::array::from_fn(|k| dot_ring_ntt(&lanes[k], &wn));
    let t0 = Instant::now();
    let mut tr = Transcript::new(b"bench");
    let c = labrador_commit(&crs, &mut tr, &w);
    let proof = prove_labrador(&crs, &mut tr, c, lanes.clone(), rhs);
    let p_ms = ms(t0);
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        let mut tr = Transcript::new(b"bench");
        absorb_labrador_commit(&mut tr, n0, &proof).unwrap();
        verify_labrador(&crs, &mut tr, lanes.clone(), rhs, &proof).unwrap();
        best = best.min(ms(t0));
    }
    println!("X^64+1  n0={n0:5}: {} rounds, proof {:.1} KiB, prove {p_ms:.0} ms, verify {best:.1} ms", proof.rounds.len(), proof.wire_bytes() as f64 / 1024.0);
}

fn ring71(n0: usize) {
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
    println!("Phi_71  n0={n0:5}: {} rounds, proof {:.1} KiB, prove {p_ms:.0} ms, verify {best:.1} ms", proof.rounds.len(), proof.wire_bytes() as f64 / 1024.0);
}

fn tail_row<R: TailRing>(name: &str, n0: usize, t: Tail) {
    let mut rng = SplitMix64::new(n0 as u64);
    let crs = tail::setup_crs::<R>(tail::crs_width::<R>(n0, t), tail::crs_rows::<R>(n0, t), [4; 32]);
    let half = 1u64 << (R::DIGIT_BITS - 1);
    let w: Vec<R> = (0..n0)
        .map(|_| R::from_signed(&(0..R::DEG).map(|_| (rng.next_u64() % (2 * half + 1)) as i64 - half as i64).collect::<Vec<_>>()))
        .collect();
    let mut xr = XofRng::from_seed([5; 32]);
    let lanes: Vec<Vec<R>> = (0..R::LANES).map(|_| (0..n0).map(|_| R::random(&mut xr)).collect()).collect();
    let rhs: Vec<R> = lanes.iter().map(|l| R::dot(l, &w)).collect();
    let t0 = Instant::now();
    let mut tr = Transcript::new(b"bench");
    let c = tail::commit(&crs, &mut tr, &w, t);
    let proof = tail::prove(&crs, &mut tr, c, lanes.clone(), rhs.clone()).expect("honest prover within the plan");
    let p_ms = ms(t0);
    let mut best = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        let mut tr = Transcript::new(b"bench");
        tail::absorb_commit(&mut tr, n0, t, &proof).unwrap();
        tail::verify(&crs, &mut tr, t, lanes.clone(), rhs.clone(), &proof).unwrap();
        best = best.min(ms(t0));
    }
    let plan = tail::plan::<R>(n0, t).expect("a plan");
    let widths: Vec<usize> = plan.iter().map(|r| r.bw).collect();
    let ranks: Vec<usize> = plan.iter().map(|r| r.rank).collect();
    let arities: Vec<usize> = plan.iter().map(|r| r.arity).collect();
    println!(
        "tail {name} n0={n0:5} R={}: {} rounds widths {widths:?} arities {arities:?} ranks {ranks:?}, final {} bits, proof {:.1} KiB, prove {p_ms:.0} ms, verify {best:.1} ms",
        t.folds,
        plan.len(),
        proof.final_witness[0],
        proof.wire_bytes() as f64 / 1024.0
    );
}

fn main() {
    println!("threads={}", dsig_field::par::threads());
    ring64(6444);
    ring71(2425);
    for n0 in [2425usize, 6444] {
        ring64(n0);
        ring71(n0);
    }
    for t in [Tail::SHIPPED, Tail::l2(2), Tail::l2(3), Tail::l2(4)] {
        tail_row::<Ring64>("X^64+1", 6444, t);
        tail_row::<Ring71>("Phi_71", 2425, t);
    }
}

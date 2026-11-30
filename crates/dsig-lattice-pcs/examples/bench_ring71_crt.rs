//! The 256-point NTT domain of `ring71` against the 144-slot CRT domain, per operation: a
//! forward transform, a reduction, and a dot product of `n` evaluated pairs (one lazy `u128`
//! multiply-accumulate per slot, folded every 32 terms as `lab.rs` does).
//!
//! `RUSTFLAGS='-C target-cpu=native' cargo run --release -p dsig-lattice-pcs --example bench_ring71_crt`

use std::hint::black_box;
use std::time::Instant;

use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_lattice_pcs::ring71::{CRT71_LEN, DEG71, NTT71_LEN, Ring71Acc, Ring71Coeff, crt_forward, crt_reduce};

fn best_ns<F: FnMut()>(reps: usize, mut f: F) -> f64 {
    let mut best = f64::MAX;
    for _ in 0..7 {
        let t = Instant::now();
        for _ in 0..reps {
            f();
        }
        best = best.min(t.elapsed().as_secs_f64() * 1e9 / reps as f64);
    }
    best
}

fn dot<const L: usize>(a: &[[Fp; L]], b: &[[Fp; L]]) -> [Fp; L] {
    let mut acc = [0u128; L];
    let mut out = [Fp::ZERO; L];
    for (k, (x, y)) in a.iter().zip(b).enumerate() {
        for s in 0..L {
            acc[s] += x[s].value() as u128 * y[s].value() as u128;
        }
        if k % 32 == 31 {
            for s in 0..L {
                out[s] += Fp::from_u128(acc[s]);
            }
            acc = [0u128; L];
        }
    }
    for s in 0..L {
        out[s] += Fp::from_u128(acc[s]);
    }
    out
}

fn main() {
    let mut rng = SplitMix64::new(7);
    let n = 2425;
    let a: Vec<Ring71Coeff> = (0..n).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp()))).collect();
    let b: Vec<Ring71Coeff> = (0..n).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp()))).collect();

    let ntt_a: Vec<[Fp; NTT71_LEN]> = a.iter().map(|x| x.to_ntt().0).collect();
    let ntt_b: Vec<[Fp; NTT71_LEN]> = b.iter().map(|x| x.to_ntt().0).collect();
    let crt_a: Vec<[Fp; CRT71_LEN]> = a.iter().map(|x| crt_forward(&x.0)).collect();
    let crt_b: Vec<[Fp; CRT71_LEN]> = b.iter().map(|x| crt_forward(&x.0)).collect();

    // Both domains compute the same dot product.
    let d256 = Ring71Acc(dot(&ntt_a, &ntt_b)).reduce();
    let d144 = crt_reduce(&dot(&crt_a, &crt_b));
    assert_eq!(d256, d144);
    let _: [Fp; DEG71] = d144.0;

    let fwd256 = best_ns(20000, || {
        black_box(black_box(&a[0]).to_ntt());
    });
    let fwd144 = best_ns(20000, || {
        black_box(crt_forward(&black_box(&a[0]).0));
    });
    let acc = dot(&ntt_a[..1], &ntt_b[..1]);
    let red256 = best_ns(20000, || {
        black_box(Ring71Acc(*black_box(&acc)).reduce());
    });
    let acc144 = dot(&crt_a[..1], &crt_b[..1]);
    let red144 = best_ns(20000, || {
        black_box(crt_reduce(black_box(&acc144)));
    });
    let dot256 = best_ns(20, || {
        black_box(dot(black_box(&ntt_a), black_box(&ntt_b)));
    });
    let dot144 = best_ns(20, || {
        black_box(dot(black_box(&crt_a), black_box(&crt_b)));
    });
    println!("forward    256: {fwd256:8.0} ns   144: {fwd144:8.0} ns   ratio {:.2}", fwd256 / fwd144);
    println!("reduce     256: {red256:8.0} ns   144: {red144:8.0} ns   ratio {:.2}", red256 / red144);
    println!("dot n={n} 256: {:8.1} us   144: {:8.1} us   ratio {:.2}", dot256 / 1e3, dot144 / 1e3, dot256 / dot144);
}

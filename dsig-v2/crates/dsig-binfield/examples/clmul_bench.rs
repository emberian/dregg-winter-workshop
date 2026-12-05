//! Time the carryless multiplications and one `GF(2^320)` product, and report which
//! implementation this build uses.
//!
//!     cargo run --release -p dsig-binfield --example clmul_bench

use std::hint::black_box;
use std::time::Instant;

use dsig_binfield::BinExt;
use dsig_binfield::clmul::{backend, clmul_portable, clmul_u64, clmul_window};
use dsig_field::rng::SplitMix64;

fn time(name: &str, n: u64, f: impl Fn(u64, u64) -> u128) {
    let mut rng = SplitMix64::new(7);
    let (mut a, b) = (rng.next_u64(), rng.next_u64());
    let start = Instant::now();
    let mut acc = 0u128;
    for _ in 0..n {
        let p = f(black_box(a), black_box(b));
        acc ^= p;
        a = a.rotate_left(1) ^ (p as u64);
    }
    black_box(acc);
    println!("{name:<16} {:7.2} ns", start.elapsed().as_nanos() as f64 / n as f64);
}

fn main() {
    println!("backend: {:?}", backend());
    let n = 20_000_000;
    time("clmul_u64", n, clmul_u64);
    time("clmul_window", n, clmul_window);
    time("clmul_portable", n / 4, clmul_portable);
    let mut rng = SplitMix64::new(9);
    let mut x = BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
    let y = BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
    let m = 5_000_000;
    let start = Instant::now();
    for _ in 0..m {
        x = black_box(x) * y;
    }
    black_box(x);
    println!("{:<16} {:7.2} ns", "BinExt mul", start.elapsed().as_nanos() as f64 / m as f64);
}

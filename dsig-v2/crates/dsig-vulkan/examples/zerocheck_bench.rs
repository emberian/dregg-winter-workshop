//! GPU time of the outer zerocheck's dense rounds (`dsig_vulkan::zerocheck::GpuZerocheck`, kernel
//! `slab_zerocheck.comp`): a region of `2^vars` packed words per side (A, B, C), its first sums and
//! every bind with the next round's sums, as the slab prover runs them; the minimum over `reps`.
//!
//! `zerocheck_bench [vars...] [--reps R]` (default `16 20`, 3 reps).

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::zerocheck::GpuZerocheck;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let at = args.iter().position(|a| a == "--reps");
    let reps: usize = at.map_or(3, |i| args[i + 1].parse().expect("reps"));
    let mut vars: Vec<usize> =
        args.iter().enumerate().filter(|&(i, _)| at.is_none_or(|r| i != r && i != r + 1)).map(|(_, a)| a.parse().expect("vars")).collect();
    if vars.is_empty() {
        vars = vec![16, 20];
    }
    let dev = Device::open().expect("open Vulkan GPU");
    println!("outer zerocheck dense rounds on {} (driver {:#x}), min of {reps}", dev.info().name, dev.info().driver_version);
    let mut rng = SplitMix64::new(0x2E40_BE4C);
    let ext = |rng: &mut SplitMix64| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
    for v in vars {
        let n = 1usize << v;
        let eq6: [BinExt; 64] = core::array::from_fn(|_| ext(&mut rng));
        let words = |rng: &mut SplitMix64| -> Vec<u64> { (0..n).map(|_| rng.next_u64()).collect() };
        let (a, b, c) = (words(&mut rng), words(&mut rng), words(&mut rng));
        let tau: Vec<BinExt> = (0..v).map(|_| ext(&mut rng)).collect();
        let rs: Vec<BinExt> = (0..v).map(|_| ext(&mut rng)).collect();
        let factors = |rest: &[BinExt]| {
            let k = rest.len().min(12);
            (eq_table(&rest[..k]), eq_table(&rest[k..]))
        };
        let mut best = f64::INFINITY;
        let mut first = None;
        for _ in 0..reps {
            let mut z = GpuZerocheck::start_words(&dev, &a, &b, &c, &eq6).expect("start");
            let (lo, hi) = factors(&tau[1..]);
            let s = z.sums(&lo, &hi).expect("sums");
            let mut last = s;
            for round in 0..v - 2 {
                let rest = &tau[round + 2..];
                let next = (z.len() / 2 >= 4).then(|| factors(rest));
                if let Some(t) = z.bind(rs[round], next.as_ref().map(|(l, h)| (&l[..], &h[..]))).expect("bind") {
                    last = t;
                }
            }
            first.get_or_insert((s, last));
            assert_eq!(first, Some((s, last)), "repeatable sums");
            best = best.min(z.kernel_ms());
        }
        println!("2^{v} words a side: {best:8.3} ms GPU kernels ({} rounds)", v - 2);
    }
}

//! GF(2^320) witness x witness products per second on the GPU, per product form
//! (`dsig_vulkan::field_bench`), with the results checked against the CPU on edge and random inputs.
//!
//! `binext_mul_rate [--log-n N] [--reps R] [--runs K]`

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::field_bench::{FORMS, MulRate, binext_mul_rate_reference, form_runs};

fn arg(name: &str, default: u64) -> u64 {
    let args: Vec<String> = std::env::args().collect();
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).map_or(default, |v| v.parse().expect("number"))
}

fn main() {
    let log_n = arg("--log-n", 20) as u32;
    let reps = arg("--reps", 64) as u32;
    let runs = arg("--runs", 5) as usize;
    let n = 1usize << log_n;
    let dev = Device::open().expect("open Vulkan GPU");
    println!("GPU: {} | driver {:#x} | {} elements x {reps} products", dev.info().name, dev.info().driver_version, n);

    let edges = [
        BinExt::ZERO,
        BinExt::ONE,
        BinExt::Y,
        BinExt([GF2_64(1u64 << 63), GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO]),
        BinExt([GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64(1u64 << 63)]),
        BinExt([GF2_64(u64::MAX); 5]),
        BinExt([GF2_64(0x8000_0000_0000_0001); 5]),
        BinExt([GF2_64(1u64 << 31), GF2_64(1u64 << 32), GF2_64(0x5555_5555_5555_5555), GF2_64(0xAAAA_AAAA_AAAA_AAAA), GF2_64(0x1b)]),
    ];
    let mut rng = SplitMix64::new(0xF1E1D);
    let mut a = Vec::with_capacity(n);
    let mut b = Vec::with_capacity(n);
    for &x in &edges {
        for &y in &edges {
            a.push(x);
            b.push(y);
        }
    }
    while a.len() < n {
        a.push(BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))));
        b.push(BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))));
    }
    // Checked: the edge pairs and the first 4,096 elements, plus every 997th.
    let checked: Vec<usize> = (0..n.min(4096)).chain((4096..n).step_by(997)).collect();

    for (form, name) in FORMS.iter().enumerate() {
        for mode in [MulRate::Chain, MulRate::Accumulate, MulRate::Shared] {
            if !form_runs(form, mode) {
                continue;
            }
            let mut times = Vec::with_capacity(runs);
            for run in 0..runs {
                let (out, ms) = dev.binext_mul_rate(form, mode, &a, &b, reps).expect("product kernel");
                if run == 0 {
                    for &e in &checked {
                        let want = binext_mul_rate_reference(mode, e, a[e], if mode == MulRate::Shared { b[0] } else { b[e] }, reps);
                        assert_eq!(out[e], want, "{name} {mode:?} element {e}");
                    }
                }
                times.push(ms);
            }
            times.sort_by(|x, y| x.partial_cmp(y).unwrap());
            let ms = times[times.len() / 2];
            let rate = (n as f64) * f64::from(reps) / (ms * 1e-3);
            println!(
                "{name:>22} {mode:>10?}: {ms:8.3} ms median of {runs} (min {:.3}) = {:7.1} M GF(2^320) products/s, {} checked equal",
                times[0],
                rate / 1e6,
                checked.len()
            );
        }
    }
}

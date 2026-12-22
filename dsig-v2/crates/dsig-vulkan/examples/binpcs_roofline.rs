//! Roofline of the BinPcs kernels: each kernel run alone on its own submission, timed by the GPU's
//! timestamps (`Device::last_kernel_ms`, least of `--reps` runs, default 5), at the shapes of a
//! `2^bits`-bit Classical128 commitment (`--bits 27,30`). One line per kernel: milliseconds,
//! bytes read and written, GB/s against the RX 6750 XT's 432 GB/s, and where products dominate,
//! GF(2^64) products per second (a product in the challenge field counted as its Karatsuba's
//! GF(2^64) products: 15 over the five limbs of GF(2^320), 6 over the three of GF(2^192)). The
//! code fold and the whole opening (phase by phase under `DSIG_PCS_TRACE`) run at both fields.

use std::rc::Rc;

use dsig_binfield::pcs::{self, BinPcsParams, BinTarget};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::binpcs::GpuBinPcsAccelerator;

const PEAK_GBS: f64 = 432.0;

fn least(dev: &Device, reps: usize, mut f: impl FnMut()) -> f64 {
    (0..reps)
        .map(|_| {
            f();
            dev.last_kernel_ms().expect("GPU timestamps")
        })
        .fold(f64::INFINITY, f64::min)
}

fn line(what: &str, ms: f64, bytes: f64, gf64_products: f64) {
    let gbs = bytes / ms / 1e6;
    let prod = if gf64_products > 0.0 { format!("  {:>7.2} G GF(2^64) products/s", gf64_products / ms / 1e6) } else { String::new() };
    println!("roofline  {what:<44} {ms:>9.3} ms  {:>8.1} MB  {gbs:>7.1} GB/s ({:>5.1}% of {PEAK_GBS}){prod}", bytes / 1e6, 100.0 * gbs / PEAK_GBS);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.windows(2).find(|w| w[0] == name).map(|w| w[1].clone());
    let bits: Vec<usize> = arg("--bits").map_or(vec![27, 30], |s| s.split(',').map(|x| x.parse().unwrap()).collect());
    let reps: usize = arg("--reps").map_or(5, |s| s.parse().unwrap());
    let dev = Rc::new(Device::open().expect("open Vulkan GPU"));
    println!("GPU: {} | CPU threads {} | load {}", dev.info().name, dsig_field::par::threads(), std::fs::read_to_string("/proc/loadavg").unwrap_or_default().trim());
    let mut rng = SplitMix64::new(0x700F);
    for &bv in &bits {
        let shipped = BinPcsParams::for_target(bv, BinTarget::Classical128).unwrap();
        let params = BinPcsParams::new_with_schedule(bv, shipped.log_inv_rate, shipped.fold_schedule.clone(), shipped.final_vars, shipped.target, 0).unwrap();
        let m = params.word_vars;
        let d0 = m + params.log_inv_rate;
        let k0 = params.fold_schedule[0];
        let n = 1usize << m;
        let n_code = 1usize << d0;
        println!("\n== 2^{bv} bits: 2^{m} words, code 2^{d0}, first fold {k0}");
        let words: Vec<u64> = (0..n).map(|_| rng.next_u64()).collect();
        let subs = params.subspaces(m + 1);

        // Commit: Mobius (m in-place XOR layers), the LCH transform (m layers of 2^(d0-1)
        // butterflies, one GF(2^64) product each), the stage-0 tree (TurboSHAKE256 over the code).
        let ms = least(&dev, reps, || drop(dev.binpcs_mobius_gf64(&words).unwrap()));
        let passes = 1.0 + (m.saturating_sub(11) as f64 / 4.0).ceil();
        line("commit: mobius", ms, passes * 2.0 * 8.0 * n as f64, 0.0);
        let coeffs: Vec<GF2_64> = words.iter().map(|&w| GF2_64(w)).collect();
        let ms = least(&dev, reps, || drop(dev.binpcs_additive_fft(&coeffs, d0, &subs).unwrap()));
        let passes = 1.0 + ((d0.saturating_sub(10)).min(m) as f64 / 3.0).ceil();
        line("commit: LCH transform", ms, passes * 2.0 * 8.0 * n_code as f64, m as f64 * (n_code / 2) as f64);
        let code: Vec<GF2_64> = (0..n_code).map(|_| GF2_64(rng.next_u64())).collect();
        let ms = least(&dev, reps, || drop(dev.bin_merkle_tree_gf64(0, &code, 1 << k0, dsig_binfield::merkle::BinMerkleHash::turboshake(dsig_binfield::merkle::DigestWidth::W32)).unwrap()));
        let leaves = n_code >> k0;
        line("commit: stage-0 tree (TurboSHAKE256)", ms, 8.0 * n_code as f64 + 2.0 * 48.0 * leaves as f64, 0.0);
        let perms = leaves as f64 * ((8.0 * (1u64 << k0) as f64 + 9.0) / 136.0).ceil() + leaves as f64;
        println!("roofline  {:<44} {:>9.2} G Keccak-p[1600,12]/s", "commit: stage-0 tree", perms / ms / 1e6);
        at_field::<BinExt>(&dev, &params, &words, &code, reps, &mut rng);
        at_field::<BinExt192>(&dev, &params, &words, &code, reps, &mut rng);
    }
}

fn rand_e<E: ChallengeField>(rng: &mut SplitMix64) -> E {
    let words: Vec<GF2_64> = (0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect();
    E::from_words(&words)
}

/// The stage-0 code fold and the whole opening of a GPU commitment, at the challenge field `E`.
fn at_field<E: ChallengeField>(dev: &Rc<Device>, params: &BinPcsParams, words: &[u64], code: &[GF2_64], reps: usize, rng: &mut SplitMix64) {
    let (bv, k0, n_code) = (params.bit_vars, params.fold_schedule[0], code.len());
    let subs = params.subspaces(params.word_vars + 1);
    let karatsuba = (E::WORDS * (E::WORDS + 1) / 2) as f64;
    println!("-- at GF(2^{})", E::BITS);
    // The old stage-0 code fold (before 87f316250): 2^(d0-1) + .. products of E by GF(2^64) and
    // E by E.
    let steps: Vec<(E, E)> = (0..k0).map(|_| (rand_e(rng), rand_e(rng))).collect();
    let ms = least(dev, reps, || drop(dev.binpcs_fold_code_base(code, 0, &steps, &subs).unwrap()));
    let prods = 2.0 * E::WORDS as f64 * (n_code / 2) as f64 + 2.0 * karatsuba * (n_code / 2) as f64;
    line("open (before): stage-0 code fold", ms, 8.0 * n_code as f64 + E::BYTES as f64 * (n_code >> k0) as f64, prods);

    // The opening on a GPU state, phase by phase.
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev.clone()).unwrap());
    let (_, st) = accel.commit_binpcs(params, words).unwrap();
    let z: Vec<E> = (0..bv).map(|_| rand_e(rng)).collect();
    let claims = vec![(z.clone(), mle_eval_bits(words, &z))];
    for _ in 0..2 {
        let t0 = std::time::Instant::now();
        let k_before = accel.stats().gpu_kernel_ms;
        let _ = pcs::open(params, &st, &claims, &mut BinTranscript::new(b"roofline")).unwrap();
        println!(
            "opening at GF(2^{}) wall {:.2} ms, GPU kernels {:.2} ms",
            E::BITS,
            t0.elapsed().as_secs_f64() * 1e3,
            accel.stats().gpu_kernel_ms - k_before
        );
    }
}

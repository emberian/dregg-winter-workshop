//! Live GPU vs CPU parity & full Bonsai 2.5 27B layer (`5120 x 17408 = 89.1M` trits,
//! `n_sis = 1024`) throughput benchmark for `Radix8-Ajtai-Dot4` (`KHR_coopmat` WMMA + packed INT8).

use std::time::Instant;

use dsig_field::rng::SplitMix64;
use dsig_lattice_pcs::radix8_ajtai::{DEG256, Radix8AjtaiCrs, Radix8Modulus};
use dsig_vulkan::Device;
use dsig_vulkan::radix8::Radix8GpuModulus;

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    xs[xs.len() / 2]
}

fn main() {
    let dev = Device::open().expect("open Vulkan GPU");
    println!(
        "GPU: {} ({}) | Vulkan {:?} | has_coopmat_int8={}",
        dev.info().name,
        dev.info().device_type,
        dev.info().api_version,
        dev.info().has_coopmat_int8
    );

    // 1. Bit-exact GPU (WMMA + Packed) == CPU parity across both Q45 (L=6) and Q49 (L=7),
    //    covering ternary {-1,0,+1}, full signed i8 [-128,127], and all-ones LEASH outlier columns!
    for (m_cpu, m_gpu, label) in [
        (Radix8Modulus::Q45, Radix8GpuModulus::Q45, "q45 (L=6)"),
        (Radix8Modulus::Q49, Radix8GpuModulus::Q49, "q49 (L=7)"),
    ] {
        let kappa = 2usize; // n_sis = 512
        let m_blocks = 2usize; // K = 512
        let n_cols = 64usize;
        let crs = Radix8AjtaiCrs::setup(m_cpu, kappa, m_blocks, [0x5A; 32]);
        let gpu_crs = dev
            .upload_radix8_crs(m_gpu, crs.n_sis(), crs.k_dim(), &crs.a_planes)
            .expect("upload CRS");

        let mut rng = SplitMix64::new(2026 + m_cpu as u64);
        let mut w = vec![0i8; crs.k_dim() * n_cols];
        for k in 0..crs.k_dim() {
            for n in 0..n_cols {
                w[k * n_cols + n] = match n % 4 {
                    0 => ((rng.next_u64() % 3) as i8) - 1, // ternary
                    1 => (rng.next_u64() & 0xff) as i8,    // full signed i8
                    2 => 1,                                // all-ones outlier
                    _ => -128,                             // extreme i8
                };
            }
        }
        let cpu_out = crs.commit_matrix_i8(&w, n_cols);
        let gpu_packed = dev.radix8_ajtai_commit_packed(&gpu_crs, &w, n_cols).expect("packed");
        assert_eq!(gpu_packed, cpu_out, "Packed GPU != CPU for {label}");
        if dev.info().has_coopmat_int8 {
            let gpu_wmma = dev.radix8_ajtai_commit_wmma(&gpu_crs, &w, n_cols).expect("wmma");
            assert_eq!(gpu_wmma, cpu_out, "WMMA GPU != CPU for {label}");
            println!("[PARITY OK] {label}: 100% bit-exact (WMMA == Packed == CPU, {}x{}x{})", crs.n_sis(), crs.k_dim(), n_cols);
        } else {
            println!("[PARITY OK] {label}: 100% bit-exact (Packed == CPU, no coopmat on this GPU)");
        }
    }

    // 2. Full Bonsai 2.5 27B Layer Benchmark:
    //    M = n_sis = 1024 (kappa = 4, d = 256), K = 5120 (20 * 256), N = 17408 (68 * 256) = 89.1M trits!
    let kappa = 4usize;
    let m_blocks = 20usize; // K = 5120
    let k_dim = m_blocks * DEG256;
    let n_cols = 17408usize;
    let n_sis = kappa * DEG256;

    let mut rng = SplitMix64::new(0xB05A1);
    let mut w_bonsai = vec![0i8; k_dim * n_cols];
    for slot in &mut w_bonsai {
        *slot = ((rng.next_u64() % 3) as i8) - 1;
    }
    let gpu_w = dev
        .upload_radix8_weights(k_dim, n_cols, &w_bonsai)
        .expect("upload Bonsai weights");

    for (m_cpu, m_gpu, label) in [
        (Radix8Modulus::Q45, Radix8GpuModulus::Q45, "q45 (L=6)"),
        (Radix8Modulus::Q49, Radix8GpuModulus::Q49, "q49 (L=7)"),
    ] {
        let crs = Radix8AjtaiCrs::setup(m_cpu, kappa, m_blocks, [0x44; 32]);
        let gpu_crs = dev
            .upload_radix8_crs(m_gpu, n_sis, k_dim, &crs.a_planes)
            .expect("upload full CRS");
        let gops = 2.0 * (m_cpu.planes() as f64) * (n_sis as f64) * (k_dim as f64) * (n_cols as f64) / 1e9;

        if dev.info().has_coopmat_int8 {
            // Warmup + spot-check bit-exactness of first 32 columns against CPU!
            let out_buf = dev
                .radix8_ajtai_commit_wmma_resident(&gpu_crs, &gpu_w)
                .expect("wmma resident warmup");
            let full_out = dev.download_u64_buffer(&out_buf).expect("download");
            // Check 4 sample columns bit-for-bit against schoolbook negacyclic polynomial commitment!
            for &col in &[0usize, 17, 8192, n_cols - 1] {
                let col_w: Vec<i8> = (0..k_dim).map(|k| w_bonsai[k * n_cols + col]).collect();
                let want = crs.commit_vector_ring_schoolbook(&col_w);
                for r in 0..kappa {
                    for c in 0..DEG256 {
                        let got = full_out[(r * DEG256 + c) * n_cols + col];
                        assert_eq!(got, want[r][c], "Bonsai layer mismatch {label} col={col} r={r} c={c}");
                    }
                }
            }
            drop(out_buf);

            let mut k_times = Vec::new();
            let mut wall_times = Vec::new();
            for _ in 0..5 {
                let t0 = Instant::now();
                let buf = dev
                    .radix8_ajtai_commit_wmma_resident(&gpu_crs, &gpu_w)
                    .expect("wmma resident");
                wall_times.push(t0.elapsed().as_secs_f64() * 1e3);
                k_times.push(dev.last_kernel_ms().unwrap_or(f64::NAN));
                drop(buf);
            }
            let kms = median(k_times);
            let wms = median(wall_times);
            let tops = gops / kms; // GOPS / ms == TOPS
            let speedup_vs_ring71 = 2026.0 / kms;
            println!(
                "[BONSAI 5120x17408 WMMA] {label} | GOPS={gops:.1} | gpu_kernel={kms:.3} ms | wall_resident={wms:.3} ms | {tops:.2} TOPS | {speedup_vs_ring71:.1}x vs Ring71 GPU (2026 ms/layer) | 4-col schoolbook parity=EXACT"
            );
        }
    }
}

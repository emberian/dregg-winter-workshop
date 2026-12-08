//! Live GPU vs CPU parity & throughput benchmark for `dsig-vulkan`:
//!   1. 32-invocation subgroup-bitsliced `GF(2^64)`/`GF(2^320)` batch multiply (`M muls/s`, `100K+` parity);
//!   2. `Chimera` GPU-resident dense `pair_products + fold` sumcheck (`2^18..2^22`, `GB/s` & `M muls/s`);
//!   3. `SumCATS` (`BDT-2 -> BDT-1`) + `Chimera` bit-table sumcheck (`2^20..2^24`, `GB/s` & speedup vs CPU);
//!   4. `VK_KHR_cooperative_matrix` (`16x16x16` `INT8 -> INT32`) LSB-parity `GF(2)` GEMM, Frigo–shelat
//!      bit contraction, and batched `ZK-Ligero(GF2^64)` LCH Additive-NTT encoding (`TOPS` & speedup vs CPU).

use std::time::Instant;

use dsig_binfield::poly::{eq_table, fold};
use dsig_binfield::zk_ligero::{
    BinZkProfile, ZkLigeroError, ZkLigeroParams, commit_ligero, commit_ligero_with_encoder, encode_ligero_rows_cpu,
};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, GF2_64};
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_vulkan::Device;
use dsig_vulkan::sumcheck::{GpuBitSumcheck, GpuDenseSumcheck};

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    xs[xs.len() / 2]
}

fn rand_exts(n: usize, seed: u64) -> Vec<BinExt> {
    let mut rng = SplitMix64::new(seed);
    (0..n)
        .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
        .collect()
}

fn main() {
    let dev = Device::open().expect("open Vulkan GPU");
    println!(
        "GPU: {} ({}) | Vulkan {:?} | sg32={} | coopmat_int8={} | CPU clmul={:?}",
        dev.info().name,
        dev.info().device_type,
        dev.info().api_version,
        dev.info().has_subgroup_size_control_32,
        dev.info().has_coopmat_int8,
        dsig_binfield::clmul::backend(),
    );
    assert!(dev.info().has_subgroup_size_control_32, "GPU must support subgroup size 32");

    // --------------------------------------------------------------------------------------------
    // 1. Direct 32-invocation subgroup-bitsliced GF(2^320) batch multiply (parity + M muls/s)
    // --------------------------------------------------------------------------------------------
    let n_mul = 1usize << 20; // 1,048,576 BinExt multiplies
    let a = rand_exts(n_mul, 0xA11CE);
    let b = rand_exts(n_mul, 0xB0B0);
    let gpu_mul = dev.binext_mul_batch(&a, &b).expect("binext_mul_batch");
    let mut cpu_mul = vec![BinExt::ZERO; n_mul];
    dsig_binfield::ext::mul_slice(&a, &b, &mut cpu_mul);
    assert_eq!(gpu_mul, cpu_mul, "1M BinExt batch multiply parity mismatch");

    let mut mul_gpu_k = Vec::new();
    let mut mul_gpu_w = Vec::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        let _ = dev.binext_mul_batch(&a, &b).unwrap();
        mul_gpu_w.push(t0.elapsed().as_secs_f64() * 1e3);
        mul_gpu_k.push(dev.last_kernel_ms().unwrap_or(f64::NAN));
    }
    let mut mul_cpu_w = Vec::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        dsig_binfield::ext::mul_slice(&a, &b, &mut cpu_mul);
        mul_cpu_w.push(t0.elapsed().as_secs_f64() * 1e3);
    }
    let mk = median(mul_gpu_k);
    let mw = median(mul_gpu_w);
    let mc = median(mul_cpu_w);
    let m_muls_s_gpu = (n_mul as f64) / (mk * 1e3); // M muls/s
    let m_muls_s_cpu = (n_mul as f64) / (mc * 1e3);
    let mul_gbs = (3.0 * (n_mul * BIN_EXT_BYTES) as f64) / (mk * 1e6);
    println!(
        "[BINEXT MUL 2^20] parity=EXACT (1,048,576 elems) | GPU kern={mk:.3} ms ({m_muls_s_gpu:.1} M muls/s, {mul_gbs:.1} GB/s) | GPU wall={mw:.3} ms | CPU={mc:.3} ms ({m_muls_s_cpu:.1} M muls/s)"
    );
    drop((a, b, gpu_mul, cpu_mul));

    // --------------------------------------------------------------------------------------------
    // 2. Single-round pair_products + fold & Multi-round Chimera GPU-resident Dense Sumcheck
    // --------------------------------------------------------------------------------------------
    for log_n in [18usize, 20, 22] {
        let n = 1usize << log_n;
        let w = rand_exts(n, 0x1000 + log_n as u64);
        let m = rand_exts(n, 0x2000 + log_n as u64);
        let challenges = rand_exts(log_n, 0x3000 + log_n as u64);

        // Single-round pair_products + fold microbenchmark (GPU vs CPU).
        let _ = dev.binext_pair_products(&w, &m).unwrap();
        let mut pp_gpu_k = Vec::new();
        for _ in 0..3 {
            let _ = dev.binext_pair_products(&w, &m).unwrap();
            pp_gpu_k.push(dev.last_kernel_ms().unwrap_or(f64::NAN));
        }
        let mut pp_cpu = Vec::new();
        let mut cpu_pp_ref = [BinExt::ZERO; 3];
        for _ in 0..3 {
            let t0 = Instant::now();
            cpu_pp_ref = dsig_field::sumcheck::pair_products(&w, &m);
            pp_cpu.push(t0.elapsed().as_secs_f64() * 1e3);
        }
        assert_eq!(dev.binext_pair_products(&w, &m).unwrap(), cpu_pp_ref);
        let ppk = median(pp_gpu_k);
        let ppc = median(pp_cpu);
        let pp_bytes = 2.0 * (n * BIN_EXT_BYTES) as f64;
        let pp_muls = 1.5 * (n as f64); // 3 muls per pair = 1.5*N muls
        println!(
            "[PAIR_PRODUCTS 2^{log_n}] parity=EXACT | GPU kern={ppk:.3} ms ({:.1} GB/s, {:.1} M muls/s) | CPU={ppc:.3} ms ({:.1} GB/s, {:.1} M muls/s) | kern_speedup={:.2}x",
            pp_bytes / (ppk * 1e6),
            pp_muls / (ppk * 1e3),
            pp_bytes / (ppc * 1e6),
            pp_muls / (ppc * 1e3),
            ppc / ppk,
        );

        // Full multi-round Chimera GPU-resident dense sumcheck (all log_n rounds) vs CPU.
        let t_gpu_tot = Instant::now();
        let mut session = GpuDenseSumcheck::start(&dev, &w, &m).unwrap();
        let upload_ms = t_gpu_tot.elapsed().as_secs_f64() * 1e3;
        let t_gpu_rounds = Instant::now();
        let mut gpu_msgs = Vec::with_capacity(log_n);
        for &r in &challenges {
            gpu_msgs.push(session.round_pair_products().unwrap());
            session.bind_checked(r).unwrap();
        }
        let gpu_rounds_ms = t_gpu_rounds.elapsed().as_secs_f64() * 1e3;
        let gpu_wall_ms = t_gpu_tot.elapsed().as_secs_f64() * 1e3;
        let stats = session.stats();

        let t_cpu = Instant::now();
        let mut w_c = w.clone();
        let mut m_c = m.clone();
        let mut cpu_msgs = Vec::with_capacity(log_n);
        for &r in &challenges {
            cpu_msgs.push(dsig_field::sumcheck::pair_products(&w_c, &m_c));
            w_c = fold(&w_c, r);
            m_c = fold(&m_c, r);
        }
        let cpu_ms = t_cpu.elapsed().as_secs_f64() * 1e3;
        assert_eq!(gpu_msgs, cpu_msgs, "Chimera dense 2^{log_n} round mismatch");
        assert_eq!(session.final_wm(), Some((w_c[0], m_c[0])));

        // Total fused HBM traffic across GPU rounds:
        // Round 0 read (80N) + fused rounds (120*(N + N/2 + ...)) ~= 320N bytes; total BinExt muls ~= 5.0 * N.
        let total_bytes = (80.0 + 240.0) * (n as f64);
        let total_muls = 5.0 * (n as f64);
        println!(
            "[CHIMERA DENSE 2^{log_n}] parity=EXACT | gpu_rounds={} cpu_rounds={} dl={} B | upload={upload_ms:.2} ms | GPU_kern={:.3} ms ({:.1} GB/s, {:.1} M muls/s) | GPU_rounds_wall={gpu_rounds_ms:.2} ms | GPU_tot={gpu_wall_ms:.2} ms | CPU={cpu_ms:.2} ms | resident_speedup={:.2}x (tot={:.2}x)",
            stats.gpu_rounds,
            stats.cpu_rounds,
            stats.bytes_downloaded,
            stats.gpu_kernel_ms,
            total_bytes / (stats.gpu_kernel_ms * 1e6),
            total_muls / (stats.gpu_kernel_ms * 1e3),
            cpu_ms / gpu_rounds_ms,
            cpu_ms / gpu_wall_ms,
        );
    }

    // --------------------------------------------------------------------------------------------
    // 3. Multi-round SumCATS (BDT-2 -> BDT-1) + Chimera Packed-Bit Sumcheck (2^20 .. 2^24)
    // --------------------------------------------------------------------------------------------
    for log_n in [20usize, 22, 24] {
        let n = 1usize << log_n;
        let w = rand_exts(n, 0x4000 + log_n as u64);
        let mut rng_bits = SplitMix64::new(0x5000 + log_n as u64);
        let m_bits: Vec<u64> = (0..n / 64).map(|_| rng_bits.next_u64()).collect();
        let challenges = rand_exts(log_n, 0x6000 + log_n as u64);

        let t_gpu_tot = Instant::now();
        let mut session = GpuBitSumcheck::start(&dev, &w, &m_bits).unwrap();
        let upload_ms = t_gpu_tot.elapsed().as_secs_f64() * 1e3;
        let t_gpu_rounds = Instant::now();
        let mut gpu_msgs = Vec::with_capacity(log_n);
        for &r in &challenges {
            gpu_msgs.push(session.round_pair_products().unwrap());
            session.bind_checked(r).unwrap();
        }
        let gpu_rounds_ms = t_gpu_rounds.elapsed().as_secs_f64() * 1e3;
        let gpu_wall_ms = t_gpu_tot.elapsed().as_secs_f64() * 1e3;
        let stats = session.stats();

        // CPU reference: full bit-exact comparison on 2^20 and 2^22; on 2^24 (16.77M elements =
        // 640 MiB w), verify round-0 bit-exactness + full 24-round algebraic consistency + final_wm!
        let (cpu_ms, parity_label) = if log_n <= 22 {
            let t_cpu = Instant::now();
            let mut w_c = w.clone();
            let mut m_c: Vec<BinExt> = (0..n)
                .map(|i| BinExt::from_bit(((m_bits[i >> 6] >> (i & 63)) & 1) == 1))
                .collect();
            let mut cpu_msgs = Vec::with_capacity(log_n);
            for &r in &challenges {
                cpu_msgs.push(dsig_field::sumcheck::pair_products(&w_c, &m_c));
                w_c = fold(&w_c, r);
                m_c = fold(&m_c, r);
            }
            let ms = t_cpu.elapsed().as_secs_f64() * 1e3;
            assert_eq!(gpu_msgs, cpu_msgs, "SumCATS+Chimera 2^{log_n} round mismatch");
            assert_eq!(session.final_wm(), Some((w_c[0], m_c[0])));
            (ms, "EXACT vs CPU")
        } else {
            // Check exact round-0 sumcheck + full 24-round algebraic chain + final_m == mle_eval_bits(m_bits, &challenges)!
            let mut r0_cpu = [BinExt::ZERO; 3];
            for j in 0..n / 2 {
                let b0 = ((m_bits[(2 * j) >> 6] >> ((2 * j) & 63)) & 1) == 1;
                let b1 = ((m_bits[(2 * j + 1) >> 6] >> ((2 * j + 1) & 63)) & 1) == 1;
                if b0 { r0_cpu[0] ^= w[2 * j]; }
                if b1 { r0_cpu[1] ^= w[2 * j + 1]; }
                if b0 ^ b1 { r0_cpu[2] ^= w[2 * j] ^ w[2 * j + 1]; }
            }
            assert_eq!(gpu_msgs[0], r0_cpu, "2^{log_n} round 0 mismatch vs CPU");
            for k in 0..log_n - 1 {
                let [c0, c1, c2] = gpu_msgs[k];
                let r = challenges[k];
                let next_claim = c0 ^ (r * ((c0 ^ c1 ^ c2) ^ (r * c2)));
                assert_eq!(gpu_msgs[k + 1][0] ^ gpu_msgs[k + 1][1], next_claim, "2^{log_n} round {k} consistency");
            }
            let want_m = dsig_binfield::poly::mle_eval_bits(&m_bits, &challenges);
            let (final_w, final_m) = session.final_wm().expect("final_wm");
            assert_eq!(final_m, want_m, "2^{log_n} final_m != mle_eval_bits");
            let [c0, c1, c2] = gpu_msgs[log_n - 1];
            let rl = challenges[log_n - 1];
            let expected_final = c0 ^ (rl * ((c0 ^ c1 ^ c2) ^ (rl * c2)));
            assert_eq!(final_w * final_m, expected_final, "2^{log_n} final product != last round eval");
            (f64::NAN, "EXACT (round-0 + 24-rd chain + mle_eval_bits on 16.77M elems)")
        };

        println!(
            "[SUMCATS+CHIMERA BIT 2^{log_n}] parity={parity_label} | gpu_rounds={} cpu_rounds={} dl={} B | upload={upload_ms:.2} ms | GPU_kern={:.3} ms | GPU_rounds_wall={gpu_rounds_ms:.2} ms | GPU_tot={gpu_wall_ms:.2} ms | CPU={cpu_ms:.2} ms",
            stats.gpu_rounds,
            stats.cpu_rounds,
            stats.bytes_downloaded,
            stats.gpu_kernel_ms,
        );
    }

    // --------------------------------------------------------------------------------------------
    // 4. VK_KHR_cooperative_matrix (16x16x16 INT8->INT32) LSB-Parity GF(2) GEMM & ZK-Ligero
    // --------------------------------------------------------------------------------------------
    if dev.info().has_coopmat_int8 {
        let mut rng = SplitMix64::new(0x7000);
        // 4a. Pure GF(2) GEMM throughput (M=1024, K=8192, N=4096 -> 68.7 GOPS over GF(2)!)
        let (m_g, k_g, n_g) = (1024usize, 8192usize, 4096usize);
        let a_g: Vec<u32> = (0..m_g * (k_g / 32)).map(|_| rng.next_u64() as u32).collect();
        let b_g: Vec<u32> = (0..k_g * (n_g / 32)).map(|_| rng.next_u64() as u32).collect();
        let _ = dev.gf2_matmul_wmma(m_g, k_g, n_g, &a_g, &b_g).unwrap();
        let mut gemm_k = Vec::new();
        for _ in 0..5 {
            let _ = dev.gf2_matmul_wmma(m_g, k_g, n_g, &a_g, &b_g).unwrap();
            gemm_k.push(dev.last_kernel_ms().unwrap_or(f64::NAN));
        }
        let gk = median(gemm_k);
        let gops = 2.0 * (m_g as f64) * (k_g as f64) * (n_g as f64) / 1e9;
        println!(
            "[GF2 WMMA GEMM {m_g}x{k_g}x{n_g}] GOPS={gops:.2} | GPU kern={gk:.3} ms | {:.2} TOPS (GF(2) LSB-parity)",
            gops / gk
        );

        // 4b. Frigo-shelat bit-packing contraction (64 x 2^18 x 320 mod 2) parity + timing.
        let log_w = 18usize;
        let words: Vec<u64> = (0..1usize << log_w).map(|_| rng.next_u64()).collect();
        let z_hi = rand_exts(log_w, 0x8000);
        let eq_hi = eq_table(&z_hi);
        let t_c = Instant::now();
        let cpu_proj = dsig_binfield::zk_bitpcs::lanes(&words, &z_hi);
        let proj_cpu_ms = t_c.elapsed().as_secs_f64() * 1e3;
        let t_g = Instant::now();
        let gpu_proj = dev.frigo_shelat_bit_contraction_wmma(&words, &eq_hi).unwrap();
        let proj_gpu_w = t_g.elapsed().as_secs_f64() * 1e3;
        let proj_gpu_k = dev.last_kernel_ms().unwrap_or(f64::NAN);
        assert_eq!(gpu_proj, cpu_proj, "Frigo-shelat bit-contraction WMMA parity mismatch");
        println!(
            "[FRIGO-SHELAT WMMA 2^{log_w} words] parity=EXACT | GPU kern={proj_gpu_k:.3} ms | GPU wall={proj_gpu_w:.2} ms | CPU={proj_cpu_ms:.2} ms"
        );

        // 4c. Batched ZK-Ligero(GF2^64) LCH Additive-NTT encoding & full commitment parity.
        for msg_len in [16_384usize, 65_536, 262_144] {
            let params = ZkLigeroParams::new(msg_len, BinZkProfile::Everyday80).unwrap();
            let d = params.log_code_cols();
            let rows_owned: Vec<Vec<GF2_64>> = (0..params.total_rows())
                .map(|_| (0..params.row_cols).map(|_| GF2_64(rng.next_u64())).collect())
                .collect();
            let refs: Vec<&[GF2_64]> = rows_owned.iter().map(Vec::as_slice).collect();

            let t_c = Instant::now();
            let cpu_enc = encode_ligero_rows_cpu(&refs, d);
            let cpu_enc_ms = t_c.elapsed().as_secs_f64() * 1e3;

            let t_g = Instant::now();
            let gpu_enc = dev.ligero_encode_rows_wmma(&refs, d).unwrap();
            let gpu_enc_w = t_g.elapsed().as_secs_f64() * 1e3;
            let gpu_enc_k = dev.last_kernel_ms().unwrap_or(f64::NAN);
            assert_eq!(gpu_enc, cpu_enc, "ZK-Ligero WMMA encode mismatch at msg_len={msg_len}");

            let msg: Vec<GF2_64> = (0..msg_len).map(|_| GF2_64(rng.next_u64())).collect();
            let (c_cpu, _) = commit_ligero(&params, &msg, &mut XofRng::from_seed([0x99; 32])).unwrap();
            let (c_gpu, _) = commit_ligero_with_encoder(&params, &msg, &mut XofRng::from_seed([0x99; 32]), |r, dd| {
                Ok::<_, ZkLigeroError>(dev.ligero_encode_rows_wmma(r, dd).expect("WMMA encode"))
            })
            .unwrap();
            assert_eq!(c_gpu, c_cpu, "ZK-Ligero commitment root mismatch at msg_len={msg_len}");

            println!(
                "[ZK-LIGERO WMMA msg={msg_len} ({}x{} -> {})] parity=EXACT (codewords + Merkle root) | GPU kern={gpu_enc_k:.3} ms | GPU wall={gpu_enc_w:.2} ms | CPU={cpu_enc_ms:.2} ms",
                params.total_rows(),
                params.row_cols,
                params.code_cols,
            );
        }
    }
}

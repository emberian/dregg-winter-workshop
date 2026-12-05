use std::time::Instant;

use dark_nonlin::dcf::DCF_MOD_MASK;
use dark_nonlin::field61::fp61_add;
use dark_nonlin::pro_rata::{eval_pro_rata_3pc, share_order_3pc};
use dark_nonlin::rmsnorm::{eval_rmsnorm_3pc, share_f64_vec_q20};
use dark_nonlin::spline3pc::{eval_spline_layer_3pc, FaultInjection, SpdzLayerContext};
use dark_nonlin::tables::{share_u32_3pc, SplineTable4096};
use dark_nonlin::BEAVER_TABLE_1_6B_BYTES;

fn main() {
    println!("=== dark-nonlin: 3-Custodian Verifiable DPF/DCF Non-Linearities Benchmark ===");

    // 1. 3-Custodian RMSNorm (d = 2048)
    let d_rms = 2048usize;
    let rsqrt_tab = SplineTable4096::rsqrt();
    let vec_x: Vec<f64> = (0..d_rms).map(|j| ((j as f64 * 0.113).sin()) * 1.35).collect();
    let gamma: Vec<f64> = (0..d_rms).map(|j| 0.9 + 0.2 * ((j as f64 * 0.053).cos())).collect();
    let eps = 1e-5;
    let x_q20 = share_f64_vec_q20(&vec_x, b"bench_rms").expect("RMSNorm input within the exact-unwrap range");

    let iters_rms = 20;
    let mut rms_key_bytes = 0usize;
    let mut last_rms = Vec::new();
    let t0 = Instant::now();
    for it in 0..iters_rms {
        let mut ctx = SpdzLayerContext::new([it as u8; 16]);
        let rms = eval_rmsnorm_3pc(&x_q20, &gamma, eps, &rsqrt_tab, &mut ctx).unwrap();
        ctx.verify_layer_batch(b"bench-rmsnorm").unwrap();
        rms_key_bytes = rms.dpf_key_bytes;
        last_rms = rms.y_q40;
    }
    let rms_ms = t0.elapsed().as_secs_f64() * 1000.0 / (iters_rms as f64);
    let mean_sq = vec_x.iter().map(|v| v * v).sum::<f64>() / (d_rms as f64) + eps;
    let inv_ref = 1.0 / mean_sq.sqrt();
    let rms_max_err = (0..d_rms).map(|j| {
        let y = SplineTable4096::decode_fp61_f64(fp61_add(fp61_add(last_rms[j][0], last_rms[j][1]), last_rms[j][2]));
        (y - vec_x[j] * gamma[j] * inv_ref).abs()
    }).fold(0.0f64, f64::max);
    let rms_total_key_bytes = 2 * rms_key_bytes;
    let rms_ratio = (BEAVER_TABLE_1_6B_BYTES as f64) / (rms_total_key_bytes as f64);
    println!(
        "[RMSNorm d={d_rms}] latency = {rms_ms:.3} ms | DPF key = {rms_key_bytes} B (pair {rms_total_key_bytes} B, {rms_ratio:.0}x < 1.6B Beaver) | max_abs_err = {rms_max_err:.3e}"
    );

    // 2. 3-Custodian SiLU (d = 4096)
    let d_silu = 4096usize;
    let silu_tab = SplineTable4096::silu();
    let silu_xs: Vec<f64> = (0..d_silu).map(|i| -15.5 + 31.0 * (i as f64) / ((d_silu - 1) as f64)).collect();
    let silu_sh: Vec<[u32; 3]> = silu_xs.iter().enumerate()
        .map(|(i, &x)| share_u32_3pc(silu_tab.encode_ring_u32(x), b"bench_silu", i as u64))
        .collect();
    let iters_silu = 5;
    let mut silu_kb = 0usize;
    let mut last_silu = Vec::new();
    let t1 = Instant::now();
    for it in 0..iters_silu {
        let mut ctx = SpdzLayerContext::new([0x40 + it as u8; 16]);
        let (out, _, kb) = eval_spline_layer_3pc(&silu_tab, &silu_sh, &mut ctx, &FaultInjection::default()).unwrap();
        ctx.verify_layer_batch(b"bench-silu").unwrap();
        silu_kb = kb;
        last_silu = out;
    }
    let silu_ms = t1.elapsed().as_secs_f64() * 1000.0 / (iters_silu as f64);
    let silu_max_err = (0..d_silu).map(|i| {
        let y = SplineTable4096::decode_fp61_f64(fp61_add(fp61_add(last_silu[i][0], last_silu[i][1]), last_silu[i][2]));
        let x = silu_xs[i];
        (y - x / (1.0 + (-x).exp())).abs()
    }).fold(0.0f64, f64::max);
    let silu_layer_bytes = 2 * d_silu * silu_kb;
    let silu_key_ratio = (BEAVER_TABLE_1_6B_BYTES as f64) / (2.0 * silu_kb as f64);
    let silu_layer_ratio = (BEAVER_TABLE_1_6B_BYTES as f64) / (silu_layer_bytes as f64);
    println!(
        "[SiLU    d={d_silu}] latency = {silu_ms:.3} ms ({:.3} us/gate) | DPF key = {silu_kb} B ({silu_key_ratio:.0}x/gate, {silu_layer_ratio:.0}x/layer < 1.6B Beaver) | max_abs_err = {silu_max_err:.3e}",
        silu_ms * 1000.0 / (d_silu as f64),
    );

    // 3. DarkCoord 3-Custodian Exact Pro-Rata Fills (N = 2048)
    let n_ord = 2048usize;
    let orders: Vec<u32> = (0..n_ord).map(|i| ((i * 19 + 3) % 31 + 1) as u32).collect();
    let demand_d: u32 = orders.iter().sum();
    let supply_s: u32 = demand_d * 41 / 100;
    let q_sh: Vec<[i128; 3]> = orders.iter().enumerate()
        .map(|(i, &q)| share_order_3pc(q, b"bench_prorata", i as u64))
        .collect();
    let iters_pr = 20;
    let mut last_rep = None;
    let t2 = Instant::now();
    for it in 0..iters_pr {
        last_rep = Some(eval_pro_rata_3pc(&q_sh, supply_s, demand_d, [0x90 + it as u8; 16]));
    }
    let pr_ms = t2.elapsed().as_secs_f64() * 1000.0 / (iters_pr as f64);
    let rep = last_rep.unwrap();
    let sum_alloc: u64 = rep.alloc_shares.iter()
        .map(|s| (s[0].wrapping_add(s[1]).wrapping_add(s[2]) & DCF_MOD_MASK) as u64)
        .sum();
    let pr_key_ratio = (BEAVER_TABLE_1_6B_BYTES as f64) / (2.0 * rep.single_dcf_key_bytes as f64);
    let pr_batch_ratio = (BEAVER_TABLE_1_6B_BYTES as f64) / (rep.total_dcf_key_bytes as f64);
    println!(
        "[ProRata N={n_ord}] latency = {pr_ms:.3} ms | DCF key = {} B ({pr_key_ratio:.0}x/order, {pr_batch_ratio:.0}x/batch < 1.6B Beaver) | conserved = {sum_alloc}/{supply_s}",
        rep.single_dcf_key_bytes,
    );
}

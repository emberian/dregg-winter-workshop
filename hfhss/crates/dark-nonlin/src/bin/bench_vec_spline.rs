//! Single-core and layer-level timings: fixed-key AES GGM against the `Keccak-p[1600,12]` GGM, and the
//! vector-payload one-round spline gate against the scalar Beaver-round gates.
//! Usage: `bench_vec_spline [--gates N] [--json PATH]`.

use dark_nonlin::aes_ggm::{vdpf_eval_full_into, vdpf_gen, AesGgm, VdpfScratch};
use dark_nonlin::dpf::{dpf_eval_full_into, dpf_gen};
use dark_nonlin::field61::P61;
use dark_nonlin::spline3pc::{eval_quad_spline_layer_3pc, FaultInjection, SpdzLayerContext};
use dark_nonlin::spline64::{eval_cubic64_spline_layer_3pc, share_u18_3pc, SplineTable64Cubic};
use dark_nonlin::tables::{share_u22_3pc, SplineTable256Quad};
use dark_nonlin::turboshake::{keccak_p1600_12, keccak_x4_backend};
use dark_nonlin::field61::fp61_dot_rot;
use dark_nonlin::vec_spline3pc::{eval_vec_spline_layer_3pc, vspline_deal, vspline_eval_share, cw_digest, OneHotBatch, VecSplineScratch, VecSplineTable};
use std::hint::black_box;
use std::time::Instant;

fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let gates: usize = arg("--gates").map(|s| s.parse().unwrap()).unwrap_or(16384);
    let json = arg("--json");

    // 1. Primitive throughput (single core).
    let g = AesGgm::new();
    let mut blocks = vec![[7u8; 16]; 4096];
    let reps = 2000;
    let t = Instant::now();
    for _ in 0..reps {
        g.left.encrypt_blocks(&mut blocks);
    }
    let aes_ns = t.elapsed().as_secs_f64() * 1e9 / (reps * blocks.len()) as f64;
    black_box(&blocks);
    let mut st = [1u64; 25];
    let kreps = 400_000;
    let t = Instant::now();
    for _ in 0..kreps {
        keccak_p1600_12(&mut st);
    }
    let keccak_ns = t.elapsed().as_secs_f64() * 1e9 / kreps as f64;
    black_box(&st);

    // 2. Full-domain evaluation, one key, domain 2^8 (256 buckets), single core.
    let (k0, _) = dpf_gen(8, 77, 1, P61, [1; 16], [2; 16]);
    let mut out = vec![0u64; 256];
    let ereps = 20_000;
    let t = Instant::now();
    for _ in 0..ereps {
        dpf_eval_full_into(&k0, &mut out);
    }
    let keccak_evalfull_us = t.elapsed().as_secs_f64() * 1e6 / ereps as f64;
    let mut evalfull_us = Vec::new();
    for l in [1usize, 3, 4] {
        let (vk, _) = vdpf_gen(&g, 8, 77, &vec![5u64; l], [1; 16], [2; 16]);
        let mut vout = vec![0u64; 256 * l];
        let mut sc = VdpfScratch::new();
        let t = Instant::now();
        for _ in 0..ereps {
            vdpf_eval_full_into(&g, &vk, &mut vout, &mut sc);
        }
        evalfull_us.push((l, t.elapsed().as_secs_f64() * 1e6 / ereps as f64));
    }

    // 2b. Per-gate CPU on one core: dealer key generation + both evaluators' full-domain lookups.
    let creps = 4000;
    let q1 = SplineTable256Quad::silu();
    let t = Instant::now();
    let mut acc = 0u64;
    let (mut va, mut vb) = (vec![0u64; 256], vec![0u64; 256]);
    for i in 0..creps {
        let (ka, kb) = dpf_gen(8, i % 256, 1, P61, [i as u8; 16], [(i >> 8) as u8; 16]);
        dpf_eval_full_into(&ka, &mut va);
        dpf_eval_full_into(&kb, &mut vb);
        for tab in [&q1.c0, &q1.c1, &q1.c2] {
            acc ^= fp61_dot_rot(&va, tab, i % 256) ^ fp61_dot_rot(&vb, tab, i % 256);
        }
    }
    let quad_scalar_core_us = t.elapsed().as_secs_f64() * 1e6 / creps as f64;
    black_box(acc);
    let mut core_vec = Vec::new();
    for (name, tab) in [("quad256", VecSplineTable::quad256(-8.0, 16.0, silu)), ("cubic64", VecSplineTable::cubic64(-8.0, 16.0, silu))] {
        let mut sc = VecSplineScratch::new();
        // One batch challenge (amortised over a batch of gates, as in the layer protocol).
        let bt = OneHotBatch::derive(&[9; 16], 0, &cw_digest([&b"batch"[..]]), tab.buckets());
        let mut timed = |with_check: bool| {
            let t = Instant::now();
            let mut acc = 0u64;
            for i in 0..creps {
                let (ka, kb) = vspline_deal(&g, &tab, (i * 2654435761usize) as u32, [i as u8; 16], [(i >> 8) as u8; 16]);
                let ch = with_check.then(|| bt.gate(i as u64, tab.payload_len()));
                let chk = ch.as_ref().map(|c| (&bt, c));
                acc ^= vspline_eval_share(&g, &tab, &ka, i as u32, chk, &mut sc).0;
                acc ^= vspline_eval_share(&g, &tab, &kb, i as u32, chk, &mut sc).0;
            }
            black_box(acc);
            t.elapsed().as_secs_f64() * 1e6 / creps as f64
        };
        let (no_chk, chk) = (timed(false), timed(true));
        core_vec.push(format!("\"{name}_vector_aes\": {no_chk:.3}, \"{name}_vector_aes_with_onehot\": {chk:.3}"));
    }

    // 3. Layer-level gates (all threads), same inputs.
    let xs: Vec<f64> = (0..gates).map(|i| -7.9 + 15.8 * ((i * 7919) % gates) as f64 / gates as f64).collect();
    let q = SplineTable256Quad::silu();
    let sh22: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u22_3pc(q.encode_ring_u22(x), b"b", i as u64)).collect();
    let mut ctx = SpdzLayerContext::new([1; 16]);
    let t = Instant::now();
    eval_quad_spline_layer_3pc(&q, &sh22, &mut ctx, &FaultInjection::default()).unwrap();
    let quad_scalar_us = t.elapsed().as_secs_f64() * 1e6 / gates as f64;

    let c = SplineTable64Cubic::silu();
    let sh18: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u18_3pc(c.encode_ring(x), b"b", i as u64)).collect();
    let mut ctx = SpdzLayerContext::new([2; 16]);
    let t = Instant::now();
    eval_cubic64_spline_layer_3pc(&c, &sh18, &mut ctx, &FaultInjection::default()).unwrap();
    let cubic_scalar_us = t.elapsed().as_secs_f64() * 1e6 / gates as f64;

    let vq = VecSplineTable::quad256(-8.0, 16.0, silu);
    let vsh22: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u22_3pc(vq.encode_ring(x), b"b", i as u64)).collect();
    let mut ctx = SpdzLayerContext::new([3; 16]);
    let t = Instant::now();
    let (_, stq) = eval_vec_spline_layer_3pc(&vq, &vsh22, &mut ctx, &FaultInjection::default()).unwrap();
    let quad_vec_us = t.elapsed().as_secs_f64() * 1e6 / gates as f64;

    let vc = VecSplineTable::cubic64(-8.0, 16.0, silu);
    let vsh18: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u18_3pc(vc.encode_ring(x), b"b", i as u64)).collect();
    let mut ctx = SpdzLayerContext::new([4; 16]);
    let t = Instant::now();
    let (_, stc) = eval_vec_spline_layer_3pc(&vc, &vsh18, &mut ctx, &FaultInjection::default()).unwrap();
    let cubic_vec_us = t.elapsed().as_secs_f64() * 1e6 / gates as f64;
    let threads = std::thread::available_parallelism().map(|p| p.get()).unwrap_or(1);

    let report = format!(
        "{{\n  \"aes_backend\": \"{:?}\",\n  \"keccak_x4_backend\": \"{}\",\n  \"threads\": {threads},\n  \"gates\": {gates},\n  \
\"aes128_ns_per_block_1core\": {aes_ns:.3},\n  \"keccak_p1600_12_ns_per_perm_1core\": {keccak_ns:.2},\n  \
\"evalfull_256_keccak_payload1_us\": {keccak_evalfull_us:.3},\n  \"evalfull_256_aes_payload_us\": {{{}}},\n  \
\"layer_us_per_gate\": {{\"quad256_scalar_beaver\": {quad_scalar_us:.3}, \"cubic64_scalar_beaver\": {cubic_scalar_us:.3}, \
\"quad256_vector_aes_onehot\": {quad_vec_us:.3}, \"cubic64_vector_aes_onehot\": {cubic_vec_us:.3}}},\n  \
\"core_us_per_gate_deal_plus_two_evals\": {{\"quad256_scalar_keccak\": {quad_scalar_core_us:.3}, {}}},\n  \"vector_key_bytes\": {{\"quad256\": {}, \"cubic64\": {}}},\n  \"vector_online_bytes_per_gate\": {{\"spline\": {}, \"one_hot_check\": {}}},\n  \
\"scalar_online_rounds\": 2,\n  \"vector_online_rounds\": 1\n}}\n",
        g.backend(),
        keccak_x4_backend(),
        evalfull_us.iter().map(|(l, us)| format!("\"L{l}\": {us:.3}")).collect::<Vec<_>>().join(", "),
        core_vec.join(", "),
        stq.key_bytes_per_evaluator,
        stc.key_bytes_per_evaluator,
        stq.online_spline_bytes_per_gate,
        stq.online_check_bytes_per_gate,
    );
    print!("{report}");
    if let Some(p) = json {
        std::fs::write(p, &report).unwrap();
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! End-to-end encrypted rank-`r` LoRA adapter `X * A_priv * B_priv` (`K -> r -> N_out`) over `C_127^(7)`
//! `ct x ct` (`n = 512`, `N = 9,216`), next to the frozen public projection `X * W_pub` in the clear.
//!
//! Usage: `c127_ctct_lora_e2e [--t-tok 512] [--k 5120] [--r 32] [--n-out 5120] [--relin galois,hybrid] [--json PATH]`
//! (`--n` below `512` is for smoke runs only: it is not 128-bit secure).

use dark_pouw::c127_ctct_lora::{
    crt_t, q_bytes, C127CtCt, C127Ring, LoraShape, OutCt, RelinMode, DEG_W, N_SECURE, T_PRIMES,
};
use dark_pouw::limb_gemm::{gemm_at_w, transpose};
use dark_pouw::xof::SeedSource;
use std::time::Instant;

fn arg(args: &[String], name: &str, default: usize) -> usize {
    args.iter().position(|a| a == name).map(|i| args[i + 1].parse().unwrap()).unwrap_or(default)
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (t_tok, k, r, n_out) = (arg(&args, "--t-tok", 512), arg(&args, "--k", 5120), arg(&args, "--r", 32), arg(&args, "--n-out", 5120));
    let json = args.iter().position(|a| a == "--json").map(|i| args[i + 1].clone());
    let n = arg(&args, "--n", N_SECURE);
    let modes: Vec<RelinMode> = args
        .iter()
        .position(|a| a == "--relin")
        .map_or("galois,hybrid", |i| args[i + 1].as_str())
        .split(',')
        .map(|m| match m {
            "galois" => RelinMode::GaloisBsgs,
            "hybrid" => RelinMode::HybridR2,
            other => panic!("unknown --relin mode {other}"),
        })
        .collect();
    let ring = C127Ring::new(n);
    let sh = LoraShape::new(ring.n, t_tok, k, r, n_out);
    let seeds = SeedSource::OsEntropy;

    let mut s = 0x0DDB_1A5E_5BAD_5EEDu64;
    let mut gen = |len: usize| -> Vec<i8> {
        (0..len)
            .map(|_| {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                ((s % 255) as i16 - 127) as i8
            })
            .collect()
    };
    let (x, a, b, w_pub) = (gen(t_tok * k), gen(k * r), gen(r * n_out), gen(k * n_out));

    // Cleartext references.
    let t0 = Instant::now();
    let xt: Vec<i32> = transpose(&x, t_tok, k).into_iter().map(i32::from).collect();
    let base: Vec<i32> = gemm_at_w(&xt, t_tok, k, &w_pub, n_out);
    let t_base = ms(t0);
    let t0 = Instant::now();
    let xa: Vec<i64> = gemm_at_w(&xt, t_tok, k, &a, r);
    let xat: Vec<i32> = transpose(&xa, t_tok, r).into_iter().map(|v| i32::try_from(v).unwrap()).collect();
    let want: Vec<i64> = gemm_at_w(&xat, t_tok, r, &b, n_out);
    let t_lora_clear = ms(t0);
    std::hint::black_box(&base);

    let mut mode_runs = Vec::new();
    let mut total_mismatches = 0usize;
    for mode in &modes {
        let mut runs = Vec::new();
        let mut per_t = Vec::new();
        let mut ksk_total = 0usize;
        for &t in &T_PRIMES {
            let t0 = Instant::now();
            let fhe = C127CtCt::keygen(&ring, t, *mode, &seeds);
            let t_keygen = ms(t0);
            let (ksk_z, ksk_xz, ksk_trace) = fhe.keys.bytes(&ring);
            ksk_total = ksk_z + ksk_xz + ksk_trace;

            let t0 = Instant::now();
            let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
            let ct_b = fhe.encrypt(&fhe.encode_b(&b, &sh), sh.r, &seeds);
            let t_enc_adapter = ms(t0);
            let t0 = Instant::now();
            let ct_x = fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds);
            let t_enc_x = ms(t0);
            let bound = fhe.check_noise(&sh);

            // Stage-1 noise from the full 4-component tensor (untimed); the timed path computes only the `r`
            // `Z`-coefficient columns of `c_0, c_1` (`tensor_rank`, bit-identical on those columns).
            let tc = fhe.tensor(&ct_x, &ct_a);
            let (_, noise_stage1) = fhe.decrypt_r2(&[&tc.c[0], &tc.c[1], &tc.c[2], &tc.c[3]]);
            drop(tc);
            let t0 = Instant::now();
            let tc = fhe.tensor_rank(&ct_x, &ct_a, sh.r);
            let t_stage1 = ms(t0);
            let t0 = Instant::now();
            let left = fhe.relinearize_extract_rank(tc);
            let t_relin = ms(t0);
            let (_, noise_relin) = fhe.decrypt_rvec(&left);
            let t0 = Instant::now();
            let left = fhe.trace_w_rvec(&left);
            let t_trace = ms(t0);
            let (_, noise_trace) = fhe.decrypt_rvec(&left);
            let t0 = Instant::now();
            let tc2 = fhe.tensor(&left, &ct_b);
            let t_stage2 = ms(t0);
            drop(left);
            let (_, noise_stage2) = fhe.decrypt_r2(&[&tc2.c[0], &tc2.c[1], &tc2.c[2], &tc2.c[3]]);
            let t0 = Instant::now();
            let out = fhe.relin_switch_out(tc2);
            let t_out = ms(t0);
            let wire = out.to_wire();
            drop(out);
            let t0 = Instant::now();
            let out = OutCt::from_wire(&wire, ring.r2len()).expect("well-formed output ciphertext");
            let (slots, noise_out) = fhe.decrypt_out(&out);
            let res = fhe.decode_out(&slots, &sh);
            let t_dec = ms(t0);
            let server_ms = t_stage1 + t_relin + t_trace + t_stage2 + t_out;
            println!(
                "{mode:?} t={t}: keygen {t_keygen:.0} ms, enc(adapter) {t_enc_adapter:.0} ms, enc(X) {t_enc_x:.0} ms | \
                 stage1 {t_stage1:.0} ms, relin+extract {t_relin:.0} ms, trace {t_trace:.0} ms, stage2 {t_stage2:.0} ms, \
                 out relin+switch {t_out:.0} ms (server {server_ms:.0} ms) | dec {t_dec:.0} ms | ksk {ksk_total} B | \
                 log2 measured [{noise_stage1:.1}, {noise_relin:.1}, {noise_trace:.1}, {noise_stage2:.1}, {noise_out:.1}] \
                 bound [{:.1}, {:.1}, {:.1}, {:.1}, {:.1} (q_0: {:.1})] | download {} B",
                bound.stage1, bound.relin, bound.trace, bound.stage2, bound.out, bound.out_q0, wire.len()
            );
            runs.push(format!(
                "      {{\"t\": {t}, \"keygen_ms\": {t_keygen:.1}, \"encrypt_adapter_ms\": {t_enc_adapter:.1}, \"encrypt_x_ms\": {t_enc_x:.1}, \
                 \"stage1_tensor_ms\": {t_stage1:.1}, \"relin_extract_ms\": {t_relin:.1}, \"trace_ms\": {t_trace:.1}, \
                 \"stage2_tensor_ms\": {t_stage2:.1}, \"out_relin_switch_ms\": {t_out:.1}, \"server_total_ms\": {server_ms:.1}, \
                 \"decrypt_ms\": {t_dec:.1}, \
                 \"log2_measured\": [{noise_stage1:.2}, {noise_relin:.2}, {noise_trace:.2}, {noise_stage2:.2}, {noise_out:.2}], \
                 \"log2_worst_case_bound\": [{:.2}, {:.2}, {:.2}, {:.2}, {:.2}], \"log2_worst_case_bound_before_q_out_switch\": {:.2}, \
                 \"ksk_bytes\": {ksk_total}, \"ksk_s_z_bytes\": {ksk_z}, \"ksk_s_xz_bytes\": {ksk_xz}, \"ksk_trace_bytes\": {ksk_trace}, \
                 \"x_upload_bytes\": {}, \"adapter_bytes\": {}, \"download_bytes\": {}, \"download_bytes_2comp_q0\": {}, \"download_bytes_4comp_q\": {}}}",
                bound.stage1, bound.relin, bound.trace, bound.stage2, bound.out, bound.out_q0,
                ct_x.wire_bytes(&ring),
                ct_a.wire_bytes(&ring) + ct_b.wire_bytes(&ring),
                wire.len(),
                2 * ring.r2len() * (64 - ring.pr[0].p.leading_zeros() as usize).div_ceil(8),
                4 * ring.r2len() * q_bytes()
            ));
            per_t.push(res);
        }
        let got = crt_t(&per_t[0], &per_t[1]);
        let mismatches = got.iter().zip(&want).filter(|(g, w)| g != w).count();
        println!("{mode:?}: X A B exact: {mismatches} mismatches of {}", want.len());
        total_mismatches += mismatches;
        mode_runs.push(format!(
            "    {{\"relin_mode\": \"{mode:?}\", \"exact_mismatches\": {mismatches}, \"ksk_bytes\": {ksk_total}, \"per_plaintext_prime\": [\n{}\n    ]}}",
            runs.join(",\n")
        ));
    }
    let useful_macs = (t_tok * k * r + t_tok * r * n_out) as f64;
    println!("cleartext W_pub {t_tok}x{k}x{n_out}: {t_base:.0} ms, cleartext LoRA: {t_lora_clear:.1} ms");
    let ring_desc = format!(
        "\"n\": {}, \"ring_dim\": {}, \"deg_w\": {DEG_W}, \"data_primes\": [{}, {}], \"special_prime\": {}, \"output_prime\": {}, \"t_primes\": [{}, {}], \"log2_q\": {:.2}",
        ring.n,
        ring.rlen(),
        ring.pr[0].p,
        ring.pr[1].p,
        ring.pr[ring.sp()].p,
        ring.pr[ring.out_idx()].p,
        T_PRIMES[0],
        T_PRIMES[1],
        (ring.q_data() as f64).log2()
    );
    let body = format!(
        "{{\n  \"what\": \"encrypted rank-r LoRA X*A*B via C127^(7) ct x ct: rank-r tensor (b_v as Z-coefficients for c_0, c_1), rank-r relinearization + extraction, W-trace on r R-ciphertexts, tensor, fused relinearization + ModSwitch to q_0, then BGV switch to the 39-bit q_out (bit-packed download); exact via CRT over two plaintext primes\",\n  \
         \"ring\": {{{ring_desc}}},\n  \"shape\": {{\"t_tok\": {t_tok}, \"k\": {k}, \"r\": {r}, \"n_out\": {n_out}, \"k1\": {}}},\n  \
         \"threads\": {},\n  \"outputs\": {},\n  \"useful_macs\": {useful_macs},\n  \
         \"cleartext_base_projection_ms\": {t_base:.1},\n  \"cleartext_lora_ms\": {t_lora_clear:.2},\n  \"modes\": [\n{}\n  ]\n}}\n",
        sh.k1,
        dark_pouw::par::num_threads(),
        want.len(),
        mode_runs.join(",\n")
    );
    if let Some(p) = json {
        std::fs::write(&p, body).unwrap();
        println!("wrote {p}");
    }
    assert_eq!(total_mismatches, 0);
}

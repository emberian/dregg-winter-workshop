// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Benchmark for Deliverable 1: Maverick RAA-Code Zero-Secret-State Information-Theoretic Verifier
//! (`vMVMD` + Recursive Sparse Batch Delegation) & Per-Request Ceremony (`RequestCeremony`)
//! over `M31` (`2^31 - 1`) and `Q_STREAM` (`~2^54`) for `Everyday80` (`>= 80`-bit IT) and
//! `Standard128` (`>= 128`-bit IT).
//!
//! Usage:
//!   `cargo run --release --example request_ceremony_raa_bench [-- --json validation/results/request_ceremony_raa_bench.json]`

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::par::num_threads;
use dark_pouw::request_ceremony::{
    verify_mvm_direct_q, verify_mvm_direct_weight, RaaBatchClaim, RaaBatchPublic, RaaEncoder,
    RaaField, RaaPhoneVerifier, RaaProfile, RaaPublicLayer, RaaStreamPublicLayer, RaaTier,
    RequestCeremony,
};
use dark_pouw::stream_reinspire::{
    StreamParams, StreamReinsPireProfile, StreamReject, StreamServerLayer,
};
use dark_pouw::xof::SeedSource;
use hfhss_benches::SplitMix64;
use serde::Serialize;
use std::time::Instant;

#[derive(Serialize)]
struct BonsaiLayerBenchRow {
    field: String,
    tier: String,
    k: usize,
    n: usize,
    batch_layers: usize,
    rows: usize,
    rep_factor: usize,
    t_sparse: usize,
    ell_reps: usize,
    soundness_bits_single: f64,
    soundness_bits_batch: f64,
    raa_encode_ms: f64,
    raa_encode_additions: usize,
    raa_encode_multiplications: usize,
    preprocess_q_ms: f64,
    server_prove_ms: f64,
    phone_verify_recursive_ms: f64,
    direct_q_verify_ms: f64,
    direct_weight_verify_ms: f64,
    phone_verifier_key_bytes: usize,
    phone_weight_bytes: usize,
    phone_secret_state_bytes: usize,
    proof_algebraic_wire_bytes: usize,
    q_aux_entries_touched: usize,
    honest_accepted: bool,
    tamper_rejected: bool,
}

#[derive(Serialize)]
struct MerkleBatchBenchRow {
    field: String,
    tier: String,
    k: usize,
    n: usize,
    batch_layers: usize,
    rows: usize,
    preprocess_full_qaux_ms: f64,
    server_prove_merkle_ms: f64,
    phone_verify_merkle_ms: f64,
    phone_verifier_key_bytes: usize,
    proof_total_wire_bytes: usize,
    honest_accepted: bool,
    tamper_y_rejected: bool,
    tamper_u_rejected: bool,
    tamper_qaux_rejected: bool,
}

#[derive(Serialize)]
struct RequestCeremonyRow {
    stream_profile: String,
    tier: String,
    upload_bytes_per_row: usize,
    e2e_ring_n: usize,
    e2e_k: usize,
    e2e_n_cols: usize,
    e2e_rows: usize,
    prestage_ms: f64,
    online_scan_ms: f64,
    raa_prove_ms: f64,
    raa_verify_and_decrypt_ms: f64,
    tamper_sk_reads: u64,
    honest_sk_reads: u64,
    verifier_retired_on_failure: bool,
    exact_plaintext_match: bool,
}

#[derive(Serialize)]
struct FullReport {
    benchmark: String,
    threads: usize,
    bonsai27b_layers: Vec<BonsaiLayerBenchRow>,
    merkle_committed_batches: Vec<MerkleBatchBenchRow>,
    request_ceremonies: Vec<RequestCeremonyRow>,
}

fn rand_weight(k: usize, n: usize, amp: i64, rng: &mut SplitMix64) -> IntWeight {
    let w: Vec<i8> = (0..k * n)
        .map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8)
        .collect();
    IntWeight::from_integers(k, n, w).expect("IntWeight")
}

fn bench_27b_layer(
    profile: RaaProfile,
    k: usize,
    n: usize,
    batch_layers: usize,
    rows: usize,
    rng: &mut SplitMix64,
) -> BonsaiLayerBenchRow {
    let field = profile.field;
    let g1 = RaaEncoder::new(field, n, profile.rep_factor, [0x41; 32]);
    let weights: Vec<IntWeight> = (0..batch_layers).map(|_| rand_weight(k, n, 12, rng)).collect();

    // Measure single-vector RAA encode latency (`0` multiplications).
    let sample_y: Vec<u64> = (0..n).map(|_| rng.next_u64() % field.modulus()).collect();
    let t_enc = Instant::now();
    let iters = 20usize;
    for _ in 0..iters {
        let z = g1.encode(&sample_y);
        std::hint::black_box(z);
    }
    let raa_encode_ms = t_enc.elapsed().as_secs_f64() * 1e3 / (iters as f64);

    // Transparent once-per-model `Q_b = W_b * G_1`.
    let t_q = Instant::now();
    let q_layers: Vec<RaaPublicLayer> = weights.iter().map(|w| RaaPublicLayer::precompute(w, &g1)).collect();
    let preprocess_q_ms = t_q.elapsed().as_secs_f64() * 1e3;

    let stream_pub = RaaBatchPublic::setup_streaming(profile, q_layers.clone(), g1.clone(), [0x52; 32]);
    let phone = RaaPhoneVerifier::new(stream_pub.phone_key.clone());

    let b_vecs: Vec<Vec<u64>> = (0..batch_layers)
        .map(|_| (0..rows * k).map(|_| rng.next_u64() % field.modulus()).collect())
        .collect();
    let y_vecs: Vec<Vec<u64>> = (0..batch_layers)
        .map(|b| field.matmul_i8(&b_vecs[b], rows, &weights[b]))
        .collect();
    let claims: Vec<RaaBatchClaim<'_>> = (0..batch_layers)
        .map(|b| RaaBatchClaim { b_rows: &b_vecs[b], y_rows: &y_vecs[b], rows })
        .collect();

    // Server delegated recursive proof.
    let t_p = Instant::now();
    let proof = stream_pub.prove_recursive_batch(&claims, b"27b-bench", false);
    let server_prove_ms = t_p.elapsed().as_secs_f64() * 1e3;

    // Phone zero-weight recursive sparse verification (mean of 10 runs).
    let t_v = Instant::now();
    let mut honest_accepted = true;
    for _ in 0..10 {
        honest_accepted &= phone.verify_recursive_batch(&claims, &proof, b"27b-bench", false);
    }
    let phone_verify_recursive_ms = t_v.elapsed().as_secs_f64() * 1e3 / 10.0;
    assert!(honest_accepted);

    // Direct checks on layer 0 for comparison.
    let t_dq = Instant::now();
    assert!(verify_mvm_direct_q(&profile, &g1, &q_layers[0], &b_vecs[0], &y_vecs[0], rows, b"direct-q"));
    let direct_q_verify_ms = t_dq.elapsed().as_secs_f64() * 1e3;

    let t_dw = Instant::now();
    assert!(verify_mvm_direct_weight(&profile, &g1, &weights[0], &b_vecs[0], &y_vecs[0], rows, b"direct-w"));
    let direct_weight_verify_ms = t_dw.elapsed().as_secs_f64() * 1e3;

    // Tamper check on 1 entry of layer 0.
    let mut y0_bad = y_vecs[0].clone();
    y0_bad[0] = field.add(y0_bad[0], 1);
    let mut claims_bad = claims.clone();
    claims_bad[0] = RaaBatchClaim { b_rows: &b_vecs[0], y_rows: &y0_bad, rows };
    let proof_bad = stream_pub.prove_recursive_batch(&claims_bad, b"27b-bench", false);
    let tamper_rejected = !phone.verify_recursive_batch(&claims_bad, &proof_bad, b"27b-bench", false);
    assert!(tamper_rejected);

    let q_aux_entries_touched = proof.q_aux_submatrix.len();
    BonsaiLayerBenchRow {
        field: field.name().to_string(),
        tier: profile.tier.name().to_string(),
        k,
        n,
        batch_layers,
        rows,
        rep_factor: profile.rep_factor,
        t_sparse: profile.t,
        ell_reps: profile.ell,
        soundness_bits_single: profile.soundness_bits_single(),
        soundness_bits_batch: profile.soundness_bits_batch(),
        raa_encode_ms,
        raa_encode_additions: g1.encode_additions(),
        raa_encode_multiplications: 0,
        preprocess_q_ms,
        server_prove_ms,
        phone_verify_recursive_ms,
        direct_q_verify_ms,
        direct_weight_verify_ms,
        phone_verifier_key_bytes: phone.key.wire_bytes(),
        phone_weight_bytes: 0,
        phone_secret_state_bytes: 0,
        proof_algebraic_wire_bytes: proof.algebraic_wire_bytes(field),
        q_aux_entries_touched,
        honest_accepted,
        tamper_rejected,
    }
}

fn bench_merkle_batch(
    profile: RaaProfile,
    k: usize,
    n: usize,
    batch_layers: usize,
    rows: usize,
    rng: &mut SplitMix64,
) -> MerkleBatchBenchRow {
    let field = profile.field;
    let g1 = RaaEncoder::new(field, n, profile.rep_factor, [0x61; 32]);
    let weights: Vec<IntWeight> = (0..batch_layers).map(|_| rand_weight(k, n, 12, rng)).collect();
    let q_layers: Vec<RaaPublicLayer> = weights.iter().map(|w| RaaPublicLayer::precompute(w, &g1)).collect();

    let t_pre = Instant::now();
    let batch_pub = RaaBatchPublic::precompute(profile, q_layers, g1, [0x72; 32]);
    let preprocess_full_qaux_ms = t_pre.elapsed().as_secs_f64() * 1e3;
    let phone = RaaPhoneVerifier::new(batch_pub.phone_key.clone());

    let b_vecs: Vec<Vec<u64>> = (0..batch_layers)
        .map(|_| (0..rows * k).map(|_| rng.next_u64() % field.modulus()).collect())
        .collect();
    let y_vecs: Vec<Vec<u64>> = (0..batch_layers)
        .map(|b| field.matmul_i8(&b_vecs[b], rows, &weights[b]))
        .collect();
    let claims: Vec<RaaBatchClaim<'_>> = (0..batch_layers)
        .map(|b| RaaBatchClaim { b_rows: &b_vecs[b], y_rows: &y_vecs[b], rows })
        .collect();

    let t_p = Instant::now();
    let proof = batch_pub.prove_recursive_batch(&claims, b"merkle-bench", true);
    let server_prove_merkle_ms = t_p.elapsed().as_secs_f64() * 1e3;

    let t_v = Instant::now();
    let honest_accepted = phone.verify_recursive_batch(&claims, &proof, b"merkle-bench", true);
    let phone_verify_merkle_ms = t_v.elapsed().as_secs_f64() * 1e3;
    assert!(honest_accepted);

    let mut y_bad = y_vecs[0].clone();
    y_bad[0] = field.add(y_bad[0], 1);
    let mut claims_bad = claims.clone();
    claims_bad[0] = RaaBatchClaim { b_rows: &b_vecs[0], y_rows: &y_bad, rows };
    let p_y = batch_pub.prove_recursive_batch(&claims_bad, b"merkle-bench", true);
    let tamper_y_rejected = !phone.verify_recursive_batch(&claims_bad, &p_y, b"merkle-bench", true);

    let mut p_u = proof.clone();
    p_u.primary_u[0][0] = field.add(p_u.primary_u[0][0], 1);
    let tamper_u_rejected = !phone.verify_recursive_batch(&claims, &p_u, b"merkle-bench", true);

    let mut p_q = proof.clone();
    p_q.q_aux_submatrix[0] = field.add(p_q.q_aux_submatrix[0], 1);
    let tamper_qaux_rejected = !phone.verify_recursive_batch(&claims, &p_q, b"merkle-bench", true);
    assert!(tamper_y_rejected && tamper_u_rejected && tamper_qaux_rejected);

    MerkleBatchBenchRow {
        field: field.name().to_string(),
        tier: profile.tier.name().to_string(),
        k,
        n,
        batch_layers,
        rows,
        preprocess_full_qaux_ms,
        server_prove_merkle_ms,
        phone_verify_merkle_ms,
        phone_verifier_key_bytes: phone.key.wire_bytes(),
        proof_total_wire_bytes: proof.total_wire_bytes(field),
        honest_accepted,
        tamper_y_rejected,
        tamper_u_rejected,
        tamper_qaux_rejected,
    }
}

fn bench_request_ceremony(stream_prof: StreamReinsPireProfile, rng: &mut SplitMix64) -> RequestCeremonyRow {
    let tier = RaaTier::from_stream_profile(stream_prof);
    let upload_bytes_per_row = stream_prof.params().upload_bytes_per_row();
    // Run full end-to-end StreamReinsPIRe + RAA augmented `b* = [B || ksk_b] [W; H']` ceremony on `n = 32`!
    let (e2e_ring_n, e2e_k, e2e_n_cols, e2e_rows) = (32usize, 64usize, 48usize, 2usize);
    let p = StreamParams::insecure_test(e2e_ring_n);
    let crs = [0x88; 32];
    let w = rand_weight(e2e_k, e2e_n_cols, 3, rng);
    let (server, mask) = StreamServerLayer::setup(&p, &crs, 7, &w, e2e_rows).expect("setup");
    let lp = &server.public;
    let raa_layer = RaaStreamPublicLayer::precompute(lp, &w, tier, [0x91; 32], [0x92; 32]).expect("raa stream");
    let phone = RaaPhoneVerifier::new(raa_layer.phone_key());

    let entropy = SeedSource::OsEntropy;
    let (mut cer_bad, up_bad) = RequestCeremony::begin_with_params(&p, tier, &crs, e2e_rows, &entropy).unwrap();
    let pre_bad = RequestCeremony::prestage_wavefront(&[(&server, &w)], &up_bad).unwrap();
    let amp = lp.x_abs_max().clamp(1, 16);
    let x: Vec<i8> = (0..e2e_rows * e2e_k)
        .map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8)
        .collect();
    let (q_bad, pend_bad) = cer_bad.encrypt_layer(lp, &x).unwrap();
    let (mut r_bad, _) = RequestCeremony::online_scan(&server, &w, &q_bad, &pre_bad[0]).unwrap();
    r_bad.b_star[0] = RaaField::QStream.add(r_bad.b_star[0], 1);
    let p_bad = raa_layer.prove_response(&q_bad, &up_bad.ksks, &r_bad, cer_bad.request_id(), true);
    assert_eq!(
        cer_bad.verify_raa_and_decrypt(pend_bad, lp, &r_bad, &mask, &phone, &p_bad, true).err(),
        Some(StreamReject::Direct)
    );
    let tamper_sk_reads = cer_bad.sk_reads();
    let _ = cer_bad.finish_request();

    // Honest ceremony reusing the EXACT SAME public `phone` verifier (0 retirement!).
    let (mut cer, up) = RequestCeremony::begin_with_params(&p, tier, &crs, e2e_rows, &entropy).unwrap();
    let t_pre = Instant::now();
    let pre = RequestCeremony::prestage_wavefront(&[(&server, &w)], &up).unwrap();
    let prestage_ms = t_pre.elapsed().as_secs_f64() * 1e3;

    let (q, pend) = cer.encrypt_layer(lp, &x).unwrap();
    let t_scan = Instant::now();
    let (resp, _) = RequestCeremony::online_scan(&server, &w, &q, &pre[0]).unwrap();
    let online_scan_ms = t_scan.elapsed().as_secs_f64() * 1e3;

    let t_pr = Instant::now();
    let proof = raa_layer.prove_response(&q, &up.ksks, &resp, cer.request_id(), true);
    let raa_prove_ms = t_pr.elapsed().as_secs_f64() * 1e3;

    let t_vd = Instant::now();
    let got = cer.verify_raa_and_decrypt(pend, lp, &resp, &mask, &phone, &proof, true).expect("honest");
    let raa_verify_and_decrypt_ms = t_vd.elapsed().as_secs_f64() * 1e3;
    let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
    let want: Vec<i64> = dark_pouw::proof_freivalds::exact_int_gemm(&xi, &w.w, e2e_rows, w.k, w.n)
        .into_iter()
        .map(|v| v as i64)
        .collect();
    let exact_plaintext_match = got == want;
    assert!(exact_plaintext_match);
    let receipt = cer.finish_request();

    RequestCeremonyRow {
        stream_profile: stream_prof.name().to_string(),
        tier: tier.name().to_string(),
        upload_bytes_per_row,
        e2e_ring_n,
        e2e_k,
        e2e_n_cols,
        e2e_rows,
        prestage_ms,
        online_scan_ms,
        raa_prove_ms,
        raa_verify_and_decrypt_ms,
        tamper_sk_reads,
        honest_sk_reads: receipt.sk_reads,
        verifier_retired_on_failure: false,
        exact_plaintext_match,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let json_path = args.iter().position(|a| a == "--json").and_then(|i| args.get(i + 1)).cloned();
    let mut rng = SplitMix64::new(0x2026_1955);

    let mut bonsai27b_layers = Vec::new();
    for &prof in &RaaProfile::ALL {
        let r1 = bench_27b_layer(prof, 5120, 5120, 1, 1, &mut rng);
        println!(
            "[27B 5120x5120 B=1] {} {}: RAA enc {:.3} ms (0 muls) | phone recursive verify {:.3} ms (key {} B, proof {:.1} KiB, {:.1}b IT) | direct_W {:.2} ms",
            r1.field, r1.tier, r1.raa_encode_ms, r1.phone_verify_recursive_ms,
            r1.phone_verifier_key_bytes, r1.proof_algebraic_wire_bytes as f64 / 1024.0,
            r1.soundness_bits_batch, r1.direct_weight_verify_ms
        );
        bonsai27b_layers.push(r1);
    }
    // Also benchmark 4-layer batched 27B FFN projection (`5120 x 17408`, `B = 1`) and 4-layer `5120 x 5120` (`B = 4`).
    for &prof in &[RaaProfile::everyday80_m31(), RaaProfile::everyday80_qstream(), RaaProfile::standard128_qstream()] {
        let r_ffn = bench_27b_layer(prof, 5120, 17408, 1, 1, &mut rng);
        println!(
            "[27B 5120x17408 B=1] {} {}: phone recursive verify {:.3} ms | proof {:.1} KiB | direct_W {:.2} ms",
            r_ffn.field, r_ffn.tier, r_ffn.phone_verify_recursive_ms,
            r_ffn.proof_algebraic_wire_bytes as f64 / 1024.0, r_ffn.direct_weight_verify_ms
        );
        bonsai27b_layers.push(r_ffn);

        let r_b4 = bench_27b_layer(prof, 5120, 5120, 4, 1, &mut rng);
        println!(
            "[27B 5120x5120 B=4] {} {}: phone recursive verify {:.3} ms ({:.3} ms/layer) | proof {:.1} KiB",
            r_b4.field, r_b4.tier, r_b4.phone_verify_recursive_ms,
            r_b4.phone_verify_recursive_ms / 4.0, r_b4.proof_algebraic_wire_bytes as f64 / 1024.0
        );
        bonsai27b_layers.push(r_b4);
    }

    let mut merkle_committed_batches = Vec::new();
    for &prof in &RaaProfile::ALL {
        let m = bench_merkle_batch(prof, 256, 256, 4, 2, &mut rng);
        println!(
            "[Merkle 256x256 B=4] {} {}: phone verify (32B root) {:.2} ms | wire {:.1} KiB",
            m.field, m.tier, m.phone_verify_merkle_ms, m.proof_total_wire_bytes as f64 / 1024.0
        );
        merkle_committed_batches.push(m);
    }

    let mut request_ceremonies = Vec::new();
    for sp in [StreamReinsPireProfile::Everyday80, StreamReinsPireProfile::Standard128] {
        let rc = bench_request_ceremony(sp, &mut rng);
        println!(
            "[RequestCeremony] {}: upload {} B/row | tamper sk_reads={} | honest sk_reads={} | verify+decrypt {:.2} ms",
            rc.stream_profile, rc.upload_bytes_per_row, rc.tamper_sk_reads, rc.honest_sk_reads, rc.raa_verify_and_decrypt_ms
        );
        request_ceremonies.push(rc);
    }

    let report = FullReport {
        benchmark: "request_ceremony_raa_bench".into(),
        threads: num_threads(),
        bonsai27b_layers,
        merkle_committed_batches,
        request_ceremonies,
    };
    let json = serde_json::to_string_pretty(&report).expect("serialize");
    if let Some(path) = json_path {
        std::fs::write(&path, format!("{json}\n")).expect("write json");
        println!("Wrote {path}");
    }
}

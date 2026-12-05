// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Benchmark and attack runs for the 1.5-server lookups and the KV prefix vault.
//!
//! `cargo run --release -p dark-pouw --example half_server_fhe_bench -- [--json validation/results/half_server_fhe_bench.json]`

use dark_pouw::half_server_fhe::*;
use dark_pouw::kv_prefix_vault::*;
use dark_pouw::par::num_threads;
use dark_pouw::stream_reinspire::{StreamReinsPireProfile, Q_STREAM};
use dark_pouw::xof::{Digest, SeedSource};
use serde_json::{json, Value};
use std::sync::Mutex;
use std::time::Instant;

const SEEDS: SeedSource = SeedSource::OsEntropy;

/// An honest helper that keeps what a curious one would see.
struct Recorder<'a> {
    inner: &'a Helper,
    queries: Mutex<Vec<HelperQuery>>,
}

impl HelperLink for Recorder<'_> {
    fn answer(&self, q: &HelperQuery) -> Result<RingCt, HalfError> {
        self.queries.lock().unwrap().push(q.clone());
        self.inner.answer(q)
    }

    fn open_canary(&self, q: &HelperQuery, u: usize, s: &Digest) -> Result<Digest, HalfError> {
        self.inner.open_canary(q, u, s)
    }
}

/// Replaces the answer to the `target`-th query it receives by the trivial ciphertext `999 * X^0`.
struct Cheater<'a> {
    inner: &'a Helper,
    n: usize,
    delta: u64,
    target: Option<usize>,
    seen: Mutex<usize>,
}

impl HelperLink for Cheater<'_> {
    fn answer(&self, q: &HelperQuery) -> Result<RingCt, HalfError> {
        let i = {
            let mut s = self.seen.lock().unwrap();
            *s += 1;
            *s - 1
        };
        if self.target.is_some_and(|t| t != i) {
            return self.inner.answer(q);
        }
        let mut c0 = vec![0u64; self.n];
        c0[0] = (999u128 * self.delta as u128 % Q_STREAM as u128) as u64;
        Ok(RingCt { c0, c1: vec![0; self.n] })
    }

    fn open_canary(&self, q: &HelperQuery, u: usize, s: &Digest) -> Result<Digest, HalfError> {
        self.inner.open_canary(q, u, s)
    }
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn ffn_run(profile: StreamReinsPireProfile) -> Value {
    let p = HalfParams::production(profile, 64).unwrap();
    let (d, h, depth) = (16, 16, 3);
    let t = Instant::now();
    let (mut client, ticket, keys) = open_request(&p, &SEEDS);
    let keygen_ms = ms(t);
    let helper = Helper::admit(ticket);
    let rec = Recorder { inner: &helper, queries: Mutex::new(Vec::new()) };
    let mut server = Server::new(keys, &SEEDS);
    let luts = ffn_luts(64);
    let layers: Vec<GatedFfnLayer> = (0..depth).map(|i| GatedFfnLayer::random(d, h, 6, &[0x42; 32], i as u64)).collect();
    let mut clear: Vec<i64> = (0..d as i64).map(|i| (i * 7 + 3) % 9 - 4).collect();
    let mut enc = client.encrypt(&clear).unwrap();
    let t = Instant::now();
    for l in &layers {
        enc = l.eval(&mut server, &rec, &enc, &luts).unwrap();
        clear = l.eval_clear(&clear, &luts, 64);
    }
    let eval_ms = ms(t);
    // Every residue through the quantised inverse square root.
    let inv = inv_sqrt_lut(64);
    let all: Vec<i64> = (-32..32).collect();
    let all_ct = client.encrypt(&all).unwrap();
    let t = Instant::now();
    let inv_ct = server.map(&rec, &all_ct, &inv).unwrap();
    let inv_ms = ms(t);
    let measured_noise = inv_ct.iter().zip(&all).map(|(c, &x)| client.noise_of(c, inv.eval(x)).unsigned_abs()).max().unwrap();
    let noise_bound = inv_ct.iter().map(|c| c.noise).max().unwrap();
    let leak_log2 = server.leak_log2();
    let stats = server.retire();
    let mut out = enc;
    out.extend(inv_ct);
    let mut want = clear;
    want.extend(all.iter().map(|&x| inv.eval(x)));
    let got = client.finish(&out).unwrap();
    let wrong = got.iter().zip(&want).filter(|(a, b)| a != b).count();
    assert_eq!(wrong, 0, "lookup outputs differ from cleartext");

    // A server posing as a client replays the victim's queries under its own ticket.
    let queries = rec.queries.into_inner().unwrap();
    let (_, rogue_ticket, _) = open_request(&p, &SEEDS);
    let rogue = Helper::admit(rogue_ticket);
    let agree = queries.iter().filter(|q| rogue.decrypt_blinded(q) == helper.decrypt_blinded(q)).count();
    // A server asks the helper to open queries under a construction it did not use.
    let opened = queries
        .iter()
        .take(64)
        .filter(|q| (0..64).any(|u| helper.open_canary(q, u, &[0x17; 32]).is_ok()))
        .count();
    let mut hist = [0u64; 64];
    for q in &queries {
        hist[helper.decrypt_blinded(q)] += 1;
    }
    let expect = queries.len() as f64 / 64.0;
    let chi2: f64 = hist.iter().map(|&c| (c as f64 - expect).powi(2) / expect).sum();

    // A helper that always answers 999 X^0.
    let (mut c2, t2, k2) = open_request(&p, &SEEDS);
    let h2 = Helper::admit(t2);
    let mut s2 = Server::new(k2, &SEEDS);
    let cheat = Cheater { inner: &h2, n: p.n(), delta: p.delta(), target: None, seen: Mutex::new(0) };
    let cts = c2.encrypt(&[1, 2, 3, 4]).unwrap();
    let cheat_caught = s2.map(&cheat, &cts, &inv) == Err(HalfError::CanaryMismatch) && !s2.is_live();
    assert!(cheat_caught);
    assert_eq!(opened, 0);

    let sec = profile.security();
    json!({
        "profile": profile.name(), "n": p.n(), "q_bits": 54, "message_modulus": 64,
        "classical_bits": sec.classical_bits, "quantum_bits": sec.quantum_bits,
        "network": { "d_model": d, "d_ff": h, "layers": depth, "lookups_per_layer": 5 * h + d, "helper_rounds_per_layer": 4 },
        "lookups": stats.lookups, "canaries": stats.canaries, "helper_rounds": stats.rounds,
        "outputs_checked": want.len(), "outputs_wrong": wrong,
        "client_keygen_ms": keygen_ms, "ffn_eval_ms": eval_ms, "ffn_ms_per_lookup": eval_ms / (depth * (5 * h + d)) as f64,
        "inv_sqrt_64_lookups_ms": inv_ms, "client_round_trips_during_eval": 0, "blind_rotations": 0,
        "upload_to_server_bytes": p.server_upload_bytes(), "ticket_to_helper_bytes": p.helper_ticket_bytes(),
        "query_bytes": p.query_bytes(), "answer_bytes": p.answer_bytes(),
        "server_to_helper_bytes": stats.server_to_helper_bytes, "helper_to_server_bytes": stats.helper_to_server_bytes,
        "output_noise_bound_log2": (noise_bound as f64).log2(), "output_noise_measured_log2": (measured_noise as f64).log2(),
        "flood_radius_log2": (p.flood_radius() as f64).log2(),
        "max_unflooded_noise_log2": (stats.max_unflooded_bound as f64).log2(),
        "request_noise_channel_tv_bound_log2": leak_log2,
        "worst_lookup_noise_channel_tv_bound_log2": (stats.max_unflooded_bound as f64 / (2.0 * p.flood_radius() as f64 + 1.0)).log2(),
        "attacks": {
            "replay_under_rogue_ticket": { "queries": queries.len(), "rogue_matches": agree, "chance_matches": expect },
            "open_real_query": { "queries": 64, "opened": opened },
            "constant_999_answers": { "detected_and_retired": cheat_caught },
            "helper_u_histogram_chi2_63dof": chi2
        }
    })
}

/// Detection rate of one corrupted answer among a 99-lookup batch (small ring: the mechanism is ring independent).
fn single_cheat_rate(trials: usize) -> Value {
    let mut p = HalfParams::insecure_test(64, 64).unwrap();
    p.leak_budget_log2 = 0;
    let lut = inv_sqrt_lut(64);
    let mut caught = 0;
    let mut slots = 0;
    for t in 0..trials {
        let (mut client, ticket, keys) = open_request(&p, &SEEDS);
        let helper = Helper::admit(ticket);
        let mut server = Server::new(keys, &SEEDS);
        let cts = client.encrypt(&[5; 99]).unwrap();
        let cheat = Cheater { inner: &helper, n: p.n(), delta: p.delta(), target: Some(t % 100), seen: Mutex::new(0) };
        caught += (server.map(&cheat, &cts, &lut) == Err(HalfError::CanaryMismatch)) as usize;
        slots = 99 + server.stats().canaries as usize;
    }
    json!({ "trials": trials, "batch_slots": slots, "corrupted_per_batch": 1, "caught": caught,
            "rate": caught as f64 / trials as f64, "expected_rate": 1.0 / slots as f64 })
}

fn vault_run() -> Value {
    let (layers, tokens, dim) = (24u32, 4096u32, 1024u32);
    let mut pages = Vec::new();
    for layer in 0..layers {
        for kind in [KvKind::Key, KvKind::Value] {
            let codes = (0..packed_code_bytes(tokens, dim)).map(|i| (i * 131 + layer as usize) as u8).collect();
            pages.push(KvPage { layer, kind, first_row: 0, rows: tokens, dim, codes, side: vec![7; tokens as usize * 4] });
        }
    }
    let snap = KvSnapshot { pages, gdn_state: vec![vec![3; 16 * 1024]; layers as usize] };
    let vault = KvPrefixVault::new(&[0x5a; 32], [1; 32]);
    let prefix: Vec<u32> = (0..tokens).collect();
    let t = Instant::now();
    let rec = vault.seal(&prefix, &snap, &SEEDS).unwrap();
    let seal_ms = ms(t);
    let t = Instant::now();
    let back = vault.open(&prefix, &rec).unwrap();
    let open_ms = ms(t);
    assert_eq!(back, snap);
    let mut bad = rec.clone();
    bad[rec.len() / 2] ^= 1;
    let tamper = vault.open(&prefix, &bad).is_err();
    let wrong_prefix = vault.open(&prefix[1..], &rec).is_err();
    assert!(tamper && wrong_prefix);

    // Two-segment softmax against the monolithic pass.
    let (d, rows) = (64usize, 4096usize);
    let gen = |n: usize, a: u64| -> Vec<f64> {
        (0..n as u64).map(|i| ((i.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(a) >> 40) as f64 / (1u64 << 23) as f64) - 1.0).collect()
    };
    let (q, k, v) = (gen(d, 1), gen(rows * d, 2), gen(rows * d, 3));
    let whole = SegmentSummary::attend(&q, &k, &v, d, 0.125).output().unwrap();
    let mut max_err = 0f64;
    for split in [0, 1, 1024, 3500, 4095, 4096] {
        let a = SegmentSummary::attend(&q, &k[..split * d], &v[..split * d], d, 0.125);
        let b = SegmentSummary::attend(&q, &k[split * d..], &v[split * d..], d, 0.125);
        let got = merge_public_private_attention(&a, &b).output().unwrap();
        max_err = got.iter().zip(&whole).fold(max_err, |m, (x, y)| m.max((x - y).abs()));
    }
    assert!(max_err < 1e-12);
    json!({
        "kv_layers": layers, "prefix_tokens": tokens, "kv_dim": dim, "record_bytes": rec.len(),
        "seal_ms": seal_ms, "open_ms": open_ms, "roundtrip_byte_exact": true,
        "tamper_rejected": tamper, "wrong_prefix_rejected": wrong_prefix,
        "two_segment_softmax_max_abs_error_f64": max_err
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args.iter().position(|a| a == "--json").and_then(|i| args.get(i + 1));
    let report = json!({
        "suite": "half_server_fhe",
        "threads": num_threads(),
        "lookups": [ffn_run(StreamReinsPireProfile::Everyday80), ffn_run(StreamReinsPireProfile::Standard128)],
        "single_targeted_cheat": single_cheat_rate(2000),
        "kv_prefix_vault": vault_run(),
    });
    let text = serde_json::to_string_pretty(&report).unwrap();
    println!("{text}");
    if let Some(p) = path {
        std::fs::write(p, text + "\n").expect("write json");
    }
}

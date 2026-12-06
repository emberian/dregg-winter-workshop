//! Release throughput benchmark of the dead-drop PIR servers on `4 KiB` slot boards.
//!
//! `dead_drop_pir_bench [--slots M,M,...] [--queries Q,Q,...] [--reps N] [--skip-rlwe]`
//!
//! For each board size `M` it reports, as one JSON line per measurement, the median wall-clock time
//! and the board scan rate (board bytes / time) of: full-domain DPF expansion, the batched two-server
//! DPF-XOR answer for each `Q`, single-server `StreamReinsPIRe-PIR` setup and answer, and Zero-Hint
//! Packed-RLWE answer. Every answer is decoded and checked against the posted payload.

use std::time::Instant;

use dark_pouw::stream_reinspire::StreamReinsPireProfile;
use dragons_breath_condenser::dead_drop::{
    dpf_eval_all, dpf_gen, open_slot, stream_pir_seed, xor_reconstruct, Board, FrozenEpochBoard, PackedRlwePirClient,
    PackedRlwePirServer, Receipt, StreamReinsPirePirClient, StreamReinsPirePirServer,
};
use dragons_breath_core::field::Xof;
use serde_json::json;

const SLOT_BYTES: usize = 4096;

/// Untimed calls before each measurement, so thread-pool wake-up and first-touch page faults are excluded.
const WARMUP: usize = 3;

fn median_ms<T>(reps: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    for _ in 0..WARMUP {
        f();
    }
    let mut times = Vec::with_capacity(reps);
    let mut last = None;
    for _ in 0..reps.max(1) {
        let t = Instant::now();
        let out = f();
        times.push(t.elapsed().as_secs_f64() * 1e3);
        last = Some(out);
    }
    times.sort_by(|a, b| a.total_cmp(b));
    (times[times.len() / 2], last.expect("at least one rep"))
}

fn emit(name: &str, m: usize, extra: serde_json::Value, ms: f64) {
    let board_bytes = (m * SLOT_BYTES) as f64;
    let mut v = json!({"bench": name, "slots": m, "slot_bytes": SLOT_BYTES, "ms": ms,
        "board_gb_per_s": board_bytes / (ms * 1e-3) / 1e9});
    if let (Some(o), Some(e)) = (v.as_object_mut(), extra.as_object()) {
        o.extend(e.clone());
    }
    println!("{v}");
}

fn fill_board(m: usize, x: &mut Xof) -> (Board, Vec<(Vec<u8>, Receipt)>) {
    let mut b = Board::new(9, m, SLOT_BYTES).expect("board");
    let mut posted = Vec::with_capacity(m);
    for _ in 0..m {
        let mut p = vec![0u8; b.max_payload()];
        x.bytes(&mut p);
        let r = b.post(&p).expect("post");
        posted.push((p, r));
    }
    (b, posted)
}

fn parse_list(s: &str) -> Vec<usize> {
    s.split(',').map(|v| v.parse().expect("comma-separated integers")).collect()
}

fn main() {
    let (mut slots, mut queries, mut reps, mut rlwe) = (vec![1024, 16_384], vec![1, 32], 31usize, true);
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        match a.as_str() {
            "--slots" => slots = parse_list(&it.next().expect("--slots needs a value")),
            "--queries" => queries = parse_list(&it.next().expect("--queries needs a value")),
            "--reps" => reps = it.next().and_then(|v| v.parse().ok()).expect("--reps needs a number"),
            "--skip-rlwe" => rlwe = false,
            other => {
                eprintln!("unknown argument {other}");
                std::process::exit(2);
            }
        }
    }
    let mut x = Xof::new(&[b"dead-drop-pir-bench"]);
    for &m in &slots {
        let (board, posted) = fill_board(m, &mut x);
        let frozen = FrozenEpochBoard::freeze(board.clone());

        let [k_probe, _] = dpf_gen(m, m / 3, &mut x).expect("dpf_gen");
        let (ms, _) = median_ms(reps, || dpf_eval_all(&k_probe));
        emit("dpf_eval_all", m, json!({"depth": k_probe.depth}), ms);

        for &q in &queries {
            let idxs: Vec<usize> = (0..q).map(|j| (j * 7919 + 11) % m).collect();
            let (mut ks0, mut ks1) = (Vec::with_capacity(q), Vec::with_capacity(q));
            for &i in &idxs {
                let [k0, k1] = dpf_gen(m, i, &mut x).expect("dpf_gen");
                ks0.push(k0);
                ks1.push(k1);
            }
            let (ms, a0) = median_ms(reps, || frozen.dpf_answer_batch(&ks0).expect("answer"));
            let a1 = frozen.dpf_answer_batch(&ks1).expect("answer");
            for (qi, &i) in idxs.iter().enumerate() {
                let got = open_slot(&xor_reconstruct(&a0[qi], &a1[qi]), &posted[i].1).expect("DPF pickup verifies");
                assert_eq!(got, posted[i].0);
            }
            emit("dpf_answer_batch", m, json!({"queries": q}), ms);
        }

        if !rlwe {
            continue;
        }
        let target = m / 2 + 1;
        let params = StreamReinsPireProfile::Everyday80.params();
        let t = Instant::now();
        let (srv, hint) = StreamReinsPirePirServer::new(&board, stream_pir_seed(9, m, SLOT_BYTES), params).expect("setup");
        emit("stream_reinspire_setup", m, json!({}), t.elapsed().as_secs_f64() * 1e3);
        let cli = StreamReinsPirePirClient::new(hint);
        let (ksk, query, state) = cli.query(target, &mut x).expect("query");
        let (ms, b_star) = median_ms(reps, || srv.answer(&query, &ksk).expect("answer"));
        let got = open_slot(&cli.recover(&state, &b_star).expect("recover"), &posted[target].1).expect("verifies");
        assert_eq!(got, posted[target].0);
        emit("stream_reinspire_answer", m, json!({}), ms);

        let psrv = PackedRlwePirServer::new(&board, 2048).expect("packed setup");
        let pcli = PackedRlwePirClient::new(m, SLOT_BYTES, 2048).expect("packed client");
        let (pq, pstate) = pcli.query(target, &mut x).expect("packed query");
        let (ms, pans) = median_ms(reps, || psrv.answer(&pq).expect("packed answer"));
        let got = open_slot(&pcli.recover(&pstate, &pans).expect("packed recover"), &posted[target].1).expect("verifies");
        assert_eq!(got, posted[target].0);
        emit("packed_rlwe_answer", m, json!({}), ms);
    }
}

//! Benchmarks of the DPF scan RAM.
//!
//! `party`: one party's work for a batch of accesses on a memory of `2^n` records (random contents): the read
//! pass (dot products) or the add pass (increments), with the role's real key set from the dealer. The other two
//! parties are not simulated; their work is the same pass with their own keys (`--role`).
//! `cluster`: three parties on three threads, end to end (shift opening, pass, reshare), with bytes and rounds.
//!
//! Every row reports the measured time, and for the party pass the two floors it is bounded by: memory traffic
//! (`2 W 8 N` bytes read, or read and written, at `--bw` GB/s) and AES (blocks per pass at `--aes-ns` ns per
//! block per thread).

use dark_ram::cluster::Cluster;
use dark_ram::RamBackend;
use dark_ram::dpf::{leaf_blocks, LEAF_SLOTS};
use dark_ram::scan::{AccessKind, DpfRam, RssMem, ScanConfig, TrustedDealer};
use std::time::Instant;

struct Args {
    mode: String,
    n_bits: Vec<usize>,
    w: usize,
    batch: Vec<usize>,
    threads: Vec<usize>,
    sub: usize,
    role: usize,
    op: String,
    reps: usize,
    bw: f64,
    aes_ns: f64,
    dealer_free: bool,
    calibrate: bool,
    tensor_cols: usize,
    json: Option<String>,
}

fn list(s: &str) -> Vec<usize> {
    s.split(',').map(|x| x.trim().parse().expect("number")).collect()
}

fn parse() -> Args {
    let mut a = Args { mode: "party".into(), n_bits: vec![20], w: 1, batch: vec![1], threads: vec![1], sub: 9, role: 0, op: "read".into(), reps: 3, bw: 0.0, aes_ns: 0.0, dealer_free: false, calibrate: true, tensor_cols: 0, json: None };
    let v: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < v.len() {
        let x = v.get(i + 1).cloned().unwrap_or_default();
        match v[i].as_str() {
            "--mode" => a.mode = x,
            "--n-bits" => a.n_bits = list(&x),
            "--w" => a.w = x.parse().unwrap(),
            "--batch" => a.batch = list(&x),
            "--threads" => a.threads = list(&x),
            "--sub" => a.sub = x.parse().unwrap(),
            "--role" => a.role = x.parse().unwrap(),
            "--op" => a.op = x,
            "--reps" => a.reps = x.parse().unwrap(),
            "--bw" => a.bw = x.parse().unwrap(),
            "--aes-ns" => a.aes_ns = x.parse().unwrap(),
            "--json" => a.json = Some(x),
            "--tensor-cols" => a.tensor_cols = x.parse().unwrap(),
            "--dealer-free" => {
                a.dealer_free = true;
                i += 1;
                continue;
            }
            "--no-calibrate" => {
                a.calibrate = false;
                i += 1;
                continue;
            }
            f => panic!("unknown flag {f}"),
        }
        i += 2;
    }
    a
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

/// AES blocks for one full evaluation of a key with payload `l` on `2^n` points: two per internal node above the
/// leaves, `leaf_blocks(l)` per leaf.
fn aes_blocks(n_bits: usize, l: usize) -> f64 {
    let leaves = (1u64 << n_bits) as f64 / LEAF_SLOTS as f64;
    2.0 * (leaves - 1.0) + leaves * leaf_blocks(l) as f64
}

/// Read bandwidth (GB/s) of `threads` threads summing a 1 GiB array, best of three.
fn measure_bw(threads: usize) -> f64 {
    let n = 1usize << 27;
    let v: Vec<u64> = (0..n as u64).collect();
    let mut best = 0.0f64;
    for _ in 0..3 {
        let t0 = Instant::now();
        let per = n.div_ceil(threads);
        let s: u64 = std::thread::scope(|sc| {
            let hs: Vec<_> = v.chunks(per).map(|c| sc.spawn(move || c.iter().fold(0u64, |a, x| a.wrapping_add(*x)))).collect();
            hs.into_iter().map(|h| h.join().unwrap()).fold(0u64, |a, x| a.wrapping_add(x))
        });
        std::hint::black_box(s);
        best = best.max((n * 8) as f64 / t0.elapsed().as_secs_f64() / 1e9);
    }
    best
}

/// Nanoseconds per AES block on one thread (8-way interleaved MMO path), best of three over 2^20 blocks.
fn measure_aes_ns() -> f64 {
    let g = dark_nonlin::aes_ggm::AesGgm::new();
    let mut blocks: Vec<[u8; 16]> = (0..1u128 << 20).map(|i| i.to_le_bytes()).collect();
    let mut tmp = Vec::new();
    let mut best = f64::MAX;
    for _ in 0..3 {
        let t0 = Instant::now();
        g.leaf.mmo_blocks(&mut blocks, &mut tmp);
        best = best.min(t0.elapsed().as_secs_f64() * 1e9 / blocks.len() as f64);
    }
    std::hint::black_box(&blocks);
    best
}

fn main() {
    let mut a = parse();
    let mut rows = Vec::new();
    let mut bw_at: Vec<(usize, f64)> = Vec::new();
    if a.calibrate {
        let aes = measure_aes_ns();
        for &th in &a.threads {
            let bw = measure_bw(th);
            bw_at.push((th, bw));
            let row = format!("{{\"mode\":\"calibrate\",\"threads\":{th},\"read_gbps\":{bw:.2},\"aes_ns_per_block_1thread\":{aes:.3},\"backend\":\"{:?}\"}}", dark_nonlin::aes_ggm::AesGgm::new().backend());
            println!("{row}");
            rows.push(row);
        }
        if a.bw == 0.0 {
            a.bw = bw_at.last().unwrap().1;
        }
        if a.aes_ns == 0.0 {
            a.aes_ns = aes;
        }
    }
    assert!(a.bw > 0.0 && a.aes_ns > 0.0, "give --bw and --aes-ns or calibrate");
    match a.mode.as_str() {
        "party" => {
            for &n in &a.n_bits {
                let mut mem = RssMem::zeros(a.role, n, a.w);
                let mut s = 1u64;
                for x in mem.a.iter_mut().chain(mem.b.iter_mut()) {
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    *x = s;
                }
                let mut ram = DpfRam::new(mem, ScanConfig { sub_depth: a.sub, threads: 1 });
                let kind = if a.op == "read" { AccessKind::Read } else { AccessKind::Modify };
                for &b in &a.batch {
                    for &th in &a.threads {
                        ram.cfg.threads = th;
                        let mut dealer = TrustedDealer::new(7);
                        // Accesses where this party plays the requested role pattern: the batch starts at t = 0.
                        let preps: Vec<_> = (0..b).map(|t| dealer.deal(t as u64, n, a.w, kind)[a.role].clone()).collect();
                        let keys_evaluated: usize = preps.iter().map(|p| match dark_ram::scan::role_of(p.t, a.role) {
                            dark_ram::scan::Role::B if a.op == "read" => 1,
                            _ => 2,
                        }).sum();
                        let l = if kind == AccessKind::Read { 1 } else { 1 + a.w };
                        let mut times = Vec::new();
                        for _ in 0..a.reps {
                            ram.t = 0;
                            let t0 = Instant::now();
                            if a.op == "read" {
                                std::hint::black_box(ram.read_pass(&preps, &vec![[3u64, 5u64]; b]));
                            } else {
                                ram.add_pass(&preps, &vec![[3u64, 5u64]; b], &vec![[vec![11u64; a.w], vec![13u64; a.w]]; b]);
                            }
                            times.push(t0.elapsed().as_secs_f64());
                        }
                        let t = median(times);
                        let nrec = (1u64 << n) as f64;
                        let mem_bytes = 2.0 * a.w as f64 * 8.0 * nrec * if a.op == "read" { 1.0 } else { 2.0 };
                        let bw = bw_at.iter().find(|(t, _)| *t == th).map(|x| x.1).unwrap_or(a.bw);
                        let floor_mem = mem_bytes / (bw * 1e9);
                        let blocks = keys_evaluated as f64 * aes_blocks(n, l);
                        let floor_aes = blocks * a.aes_ns * 1e-9 / th as f64;
                        let row = format!(
                            "{{\"mode\":\"party\",\"op\":\"{}\",\"role\":{},\"n_bits\":{},\"w\":{},\"batch\":{},\"threads\":{},\"sub\":{},\"secs\":{:.6},\"ns_per_record_per_access\":{:.3},\"floor_mem_secs\":{:.6},\"floor_aes_secs\":{:.6},\"aes_blocks\":{:.0},\"keys\":{}}}",
                            a.op, a.role, n, a.w, b, th, a.sub, t, t * 1e9 / nrec / b as f64, floor_mem, floor_aes, blocks, keys_evaluated
                        );
                        println!("{row}");
                        rows.push(row);
                    }
                }
            }
        }
        "cluster" => {
            for &n in &a.n_bits {
                for &b in &a.batch {
                    for &th in &a.threads {
                        let mut c = Cluster::new(n, a.w, ScanConfig { sub_depth: a.sub, threads: th }, 3);
                        c.dealer_free = a.dealer_free;
                        let plain: Vec<u64> = (0..(1u64 << n) * a.w as u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
                        c.load(&plain);
                        let idx: Vec<u64> = (0..b as u64).map(|i| (i * 7919) % (1 << n)).collect();
                        let mut tdealer = dark_ram::tensor::TensorDealer::new(5);
                        let mut times = Vec::new();
                        let stats0: Vec<_> = c.parties.iter().map(|p| p.ctx.stats.clone()).collect();
                        let d0 = c.dealer_bytes;
                        for _ in 0..a.reps {
                            let t0 = Instant::now();
                            let got = if a.op == "read" && a.tensor_cols > 0 {
                                let shape = dark_ram::tensor::TensorShape { r_bits: n - a.tensor_cols, c_bits: a.tensor_cols };
                                let cols = 1u64 << a.tensor_cols;
                                let pairs: Vec<(u64, u64)> = idx.iter().map(|&i| (i / cols, i % cols)).collect();
                                c.read_batch_tensor(shape, &pairs, &mut tdealer).unwrap()
                            } else if a.op == "read" {
                                c.read_batch(&idx).unwrap()
                            } else {
                                let v: Vec<Vec<u64>> = (0..b).map(|k| vec![k as u64; a.w]).collect();
                                c.add_batch(&idx, &v).unwrap();
                                vec![]
                            };
                            times.push(t0.elapsed().as_secs_f64());
                            if a.op == "read" {
                                for (k, &i) in idx.iter().enumerate() {
                                    assert_eq!(got[k], plain[i as usize * a.w..(i as usize + 1) * a.w], "read check");
                                }
                            }
                        }
                        let t = median(times);
                        let sent: Vec<u64> = c.parties.iter().zip(&stats0).map(|(p, s)| (p.ctx.stats.sent_bytes - s.sent_bytes) / a.reps as u64).collect();
                        let rounds = (c.parties[0].ctx.stats.rounds - stats0[0].rounds) / a.reps as u64;
                        let dealer: Vec<u64> = (0..3).map(|j| (c.dealer_bytes[j] - d0[j]) / a.reps as u64).collect();
                        let row = format!(
                            "{{\"mode\":\"cluster\",\"tensor_cols\":{},\"dealer_free\":{},\"op\":\"{}\",\"n_bits\":{},\"w\":{},\"batch\":{},\"threads\":{},\"sub\":{},\"secs\":{:.6},\"secs_per_access\":{:.6},\"online_bytes_sent\":{:?},\"rounds\":{},\"dealer_bytes\":{:?}}}",
                            a.tensor_cols, a.dealer_free, a.op, n, a.w, b, th, a.sub, t, t / b as f64, sent, rounds, dealer
                        );
                        println!("{row}");
                        rows.push(row);
                    }
                }
            }
        }
        m => panic!("unknown mode {m}"),
    }
    if let Some(p) = a.json {
        std::fs::write(&p, format!("[\n{}\n]\n", rows.join(",\n"))).expect("write json");
    }
}

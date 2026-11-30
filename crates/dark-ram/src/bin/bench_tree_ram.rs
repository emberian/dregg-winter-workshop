//! Per-access cost of backend (b), the Circuit ORAM tree RAM, next to backend (a), the DPF scan RAM, at the same
//! sizes. Both run three parties on three threads of one box with in-process channels (one thread per party).
//!
//! Each row reports, per access:
//! - `measured_s`: median wall time of `--accesses` accesses at random indices (after `--warm`);
//! - bytes and rounds from the backends' counters (`RamBackend::cost`, split into online, dealt correction words and
//!   the scan RAM's DPF generation for the tree; online and DPF generation for the scan);
//! - the protocol ideal for the tree (`Layout::ideal`: gates, key evaluations, online rounds);
//! - the physical floor: for the tree, all bytes sent by the busiest party over a link of `--link-gbps`; for the scan,
//!   the memory traffic of the three parties' passes at the box's measured streaming bandwidth (`mem_gbs`, measured
//!   here with three threads, as the parties share one memory system in this harness);
//! - `net_model_s`: rounds x `--rtt-us` plus the link floor, the time the same protocol would need between three
//!   machines (the in-process harness has near-zero round latency).

use dark_ram::cluster::Cluster;
use dark_ram::scan::ScanConfig;
use dark_ram::tree::{Op, TreeCluster, TreeParams};
use dark_ram::RamBackend;
use std::time::Instant;

struct Args {
    n_bits: Vec<usize>,
    w: Vec<usize>,
    z: usize,
    stash: usize,
    pack: usize,
    base: usize,
    accesses: usize,
    warm: usize,
    backends: Vec<String>,
    scan_dealer_free: bool,
    link_gbps: f64,
    rtt_us: f64,
    json: Option<String>,
}

fn list(s: &str) -> Vec<usize> {
    s.split(',').map(|x| x.trim().parse().expect("number")).collect()
}

fn parse() -> Args {
    let mut a = Args {
        n_bits: vec![16],
        w: vec![1],
        z: 4,
        stash: 32,
        pack: 4,
        base: 12,
        accesses: 10,
        warm: 2,
        backends: vec!["tree".into(), "scan".into()],
        scan_dealer_free: true,
        link_gbps: 10.0,
        rtt_us: 100.0,
        json: None,
    };
    let v: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < v.len() {
        let x = v.get(i + 1).cloned().unwrap_or_default();
        match v[i].as_str() {
            "--n-bits" => a.n_bits = list(&x),
            "--w" => a.w = list(&x),
            "--z" => a.z = x.parse().unwrap(),
            "--stash" => a.stash = x.parse().unwrap(),
            "--pack" => a.pack = x.parse().unwrap(),
            "--base" => a.base = x.parse().unwrap(),
            "--accesses" => a.accesses = x.parse().unwrap(),
            "--warm" => a.warm = x.parse().unwrap(),
            "--backends" => a.backends = x.split(',').map(String::from).collect(),
            "--scan-dealer-free" => a.scan_dealer_free = x == "1",
            "--link-gbps" => a.link_gbps = x.parse().unwrap(),
            "--rtt-us" => a.rtt_us = x.parse().unwrap(),
            "--json" => a.json = Some(x),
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

fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Streaming read bandwidth with three threads over 3 x 256 MiB (GB/s).
fn mem_bandwidth() -> f64 {
    let n = 32usize << 20;
    let bufs: Vec<Vec<u64>> = (0..3).map(|t| (0..n as u64).map(|i| i ^ t).collect()).collect();
    let mut best = 0f64;
    for _ in 0..3 {
        let t0 = Instant::now();
        let s: u64 = std::thread::scope(|sc| {
            let hs: Vec<_> = bufs.iter().map(|b| sc.spawn(move || b.iter().fold(0u64, |a, x| a.wrapping_add(*x)))).collect();
            hs.into_iter().map(|h| h.join().unwrap()).fold(0, u64::wrapping_add)
        });
        std::hint::black_box(s);
        best = best.max(3.0 * 8.0 * n as f64 / t0.elapsed().as_secs_f64() / 1e9);
    }
    best
}

fn main() {
    let a = parse();
    let mem_gbs = mem_bandwidth();
    eprintln!("streaming read bandwidth (3 threads): {mem_gbs:.1} GB/s");
    let link_bps = a.link_gbps * 1e9 / 8.0;
    let mut rows = Vec::new();
    for &n in &a.n_bits {
        for &w in &a.w {
            let nrec = 1u64 << n;
            let idx: Vec<u64> = (0..(a.warm + a.accesses) as u64).map(|k| mix(k ^ (n as u64) << 32) % nrec).collect();
            if a.backends.iter().any(|b| b == "tree") {
                let p = TreeParams { n_bits: n, w, z: a.z, stash: a.stash, pack_bits: a.pack, base_bits: a.base };
                let t0 = Instant::now();
                let mut c = TreeCluster::new(p, 1);
                let load_s = t0.elapsed().as_secs_f64();
                let ideal = c.lay.ideal();
                let mut times = Vec::new();
                let mut max_stash = vec![0usize; c.lay.trees.len()];
                for (k, &i) in idx.iter().enumerate() {
                    let sh = c.share_words(&[i]);
                    let t = Instant::now();
                    c.access_shared([sh[0][0], sh[1][0], sh[2][0]], [Op::Read, Op::Read, Op::Read]).expect("tree access");
                    let dt = t.elapsed().as_secs_f64();
                    if k >= a.warm {
                        times.push(dt);
                    }
                    for (m, o) in max_stash.iter_mut().zip(c.stash_occupancy()) {
                        *m = (*m).max(o);
                    }
                }
                let e = c.access_log.last().unwrap().clone();
                // Online rounds are the same in every access (the DPF generation's depend on the rotating roles).
                let online_rounds = |x: &[dark_ram::tree::AccessWork; 3]| x.iter().map(|y| y.rounds - y.prep.rounds).collect::<Vec<_>>();
                assert!(c.access_log.iter().all(|x| online_rounds(x) == online_rounds(&e)));
                let online: Vec<u64> = e.iter().map(|x| x.sent_bytes - x.mpc.deal_bytes - x.prep.bytes).collect();
                let deal: Vec<u64> = e.iter().map(|x| x.mpc.deal_bytes).collect();
                let prep: Vec<u64> = e.iter().map(|x| x.prep.bytes).collect();
                let busiest = e.iter().map(|x| x.sent_bytes).max().unwrap() as f64;
                let rounds_on = e[0].rounds - e[0].prep.rounds;
                let rounds_prep = e.iter().map(|x| x.prep.rounds).max().unwrap();
                let floor = busiest / link_bps;
                let net = (e.iter().map(|x| x.rounds).max().unwrap() as f64) * a.rtt_us * 1e-6 + floor;
                let meas = median(times.clone());
                let row = format!(
                    "{{\"backend\":\"tree\",\"n_bits\":{n},\"w\":{w},\"z\":{},\"stash\":{},\"pack_bits\":{},\"base_bits\":{},\"trees\":{},\"load_s\":{load_s:.3},\"measured_s\":{meas:.6},\"min_s\":{:.6},\"max_s\":{:.6},\"online_bytes\":{online:?},\"deal_bytes\":{deal:?},\"prep_bytes\":{prep:?},\"online_rounds\":{rounds_on},\"prep_rounds\":{rounds_prep},\"ideal_gates\":{},\"ideal_dcf_evals\":{},\"ideal_dpf_evals\":{},\"ideal_online_rounds\":{},\"reshare_words\":{},\"floor_link_s\":{floor:.6},\"net_model_s\":{net:.6},\"link_gbps\":{},\"rtt_us\":{},\"max_stash\":{max_stash:?}}}",
                    a.z,
                    a.stash,
                    a.pack,
                    a.base,
                    c.lay.trees.len(),
                    times.iter().cloned().fold(f64::MAX, f64::min),
                    times.iter().cloned().fold(0.0, f64::max),
                    ideal.gates,
                    ideal.dcf_evals,
                    ideal.dpf_evals,
                    ideal.online_rounds,
                    e.iter().map(|x| x.mpc.reshare_words).sum::<u64>(),
                    a.link_gbps,
                    a.rtt_us
                );
                println!("{row}");
                rows.push(row);
            }
            if a.backends.iter().any(|b| b == "scan") {
                let t0 = Instant::now();
                let mut c = Cluster::new(n, w, ScanConfig { sub_depth: 9, threads: 1 }, 1);
                c.dealer_free = a.scan_dealer_free;
                let load_s = t0.elapsed().as_secs_f64();
                for op in ["read", "write"] {
                    let mut times = Vec::new();
                    let rounds_of = |c: &Cluster| -> [u64; 3] { std::array::from_fn(|j| c.parties[j].ctx.stats.rounds) };
                    let mut last = (c.cost(), [0u64; 3], [0u64; 3]);
                    for (k, &i) in idx.iter().enumerate() {
                        let before = (c.cost(), std::array::from_fn::<u64, 3, _>(|j| c.parties[j].ctx.stats.sent_bytes), rounds_of(&c));
                        let t = Instant::now();
                        if op == "read" {
                            std::hint::black_box(c.read_batch(&[i]).expect("scan read"));
                        } else {
                            c.write(i, &vec![k as u64; w]).expect("scan write");
                        }
                        let dt = t.elapsed().as_secs_f64();
                        if k >= a.warm {
                            times.push(dt);
                        }
                        last = before;
                    }
                    let after = (c.cost(), std::array::from_fn::<u64, 3, _>(|j| c.parties[j].ctx.stats.sent_bytes), rounds_of(&c));
                    // The last access's deltas; with dealer-free preprocessing `sent_bytes` includes DPF generation.
                    let sent: Vec<u64> = (0..3).map(|j| after.1[j] - last.1[j]).collect();
                    let dealer: Vec<u64> = (0..3).map(|j| after.0.dealer_bytes[j] - last.0.dealer_bytes[j]).collect();
                    // Rounds a party counts depend on its rotating role in the DPF generation: report the largest.
                    let rounds = (0..3).map(|j| after.2[j] - last.2[j]).max().unwrap();
                    let passes = if op == "read" { 16.0 } else { 48.0 }; // bytes per record word: read 2 components; write adds a read-modify-write pass
                    let floor = 3.0 * passes * w as f64 * nrec as f64 / (mem_gbs * 1e9);
                    let meas = median(times.clone());
                    let net = rounds as f64 * a.rtt_us * 1e-6 + floor;
                    let row = format!(
                        "{{\"backend\":\"scan\",\"op\":\"{op}\",\"n_bits\":{n},\"w\":{w},\"dealer_free\":{},\"load_s\":{load_s:.3},\"measured_s\":{meas:.6},\"min_s\":{:.6},\"max_s\":{:.6},\"sent_bytes\":{sent:?},\"dealer_bytes\":{dealer:?},\"rounds\":{rounds},\"floor_mem_s\":{floor:.6},\"mem_gbs\":{mem_gbs:.2},\"net_model_s\":{net:.6},\"rtt_us\":{}}}",
                        a.scan_dealer_free,
                        times.iter().cloned().fold(f64::MAX, f64::min),
                        times.iter().cloned().fold(0.0, f64::max),
                        a.rtt_us
                    );
                    println!("{row}");
                    rows.push(row);
                }
            }
        }
    }
    if let Some(p) = a.json {
        std::fs::write(&p, format!("[\n{}\n]\n", rows.join(",\n"))).expect("write json");
    }
}

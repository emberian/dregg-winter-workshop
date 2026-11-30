//! Per-access cost of backend (b), the Circuit ORAM tree RAM, next to backend (a), the DPF scan RAM, at the same
//! sizes. Each backend runs its three parties on three threads of one process; every message gets a one-way latency
//! `L` ([`dark_ram::mpc::DelayChan`], busy-wait), so a round costs `L` as between machines, and the measured wall time
//! contains compute, rounds and bytes together. Run it on at least three free cores (one per custodian): the script
//! should check `nproc`.
//!
//! Units: a tree access is a logical read (it remaps the block and runs two evictions; writes cost the same); the scan
//! is measured for reads and for writes. The scan runs with dealer-free DPF generation (`scan-df`, what the tree uses
//! at its bottom level) or with an ideal trusted dealer (`scan-td`, a fourth party, faster).
//!
//! For each configuration and each seed a fresh instance is built and `--warm` accesses are discarded, then
//! `--accesses` are timed at indices from a seeded ChaCha stream; a row reports the median per seed, and the median,
//! minimum and maximum over seeds. Bytes are per access and party: online, dealt correction words, DPF generation.
//! The protocol ideal of the tree (`Layout::ideal`) and its physical floor (busiest party's bytes over `--link-gbps`)
//! are printed with it; for the scan the floor is its memory traffic at the measured streaming bandwidth.
//!
//! `--stash-run K`: one tree, `K` accesses without latency, the stash occupancy after every access (histogram).

use dark_ram::dkg;
use dark_ram::mpc::{delay_mesh, DelayChan};
use dark_ram::rss::{local_own_seed, local_pair_seeds, share_plain, PartyCtx, RssVec, RssWord};
use dark_ram::scan::{AccessKind, AccessPrep, DpfRam, RssMem, ScanConfig, TrustedDealer};
use dark_ram::tree::{Op, TreeCluster, TreeParams};
use dark_ram::RamBackend;
use dark_nonlin::dpf_dkg3::MemChan;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use std::time::{Duration, Instant};

struct Args {
    n_bits: Vec<usize>,
    w: Vec<usize>,
    z: usize,
    stash: usize,
    pack: usize,
    base: usize,
    sub: usize,
    accesses: usize,
    warm: usize,
    seeds: u64,
    backends: Vec<String>,
    latency_us: Vec<f64>,
    link_gbps: f64,
    stash_run: usize,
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
        sub: 9,
        accesses: 40,
        warm: 10,
        seeds: 5,
        backends: vec!["tree".into(), "scan-df".into(), "scan-td".into()],
        latency_us: vec![0.0],
        link_gbps: 10.0,
        stash_run: 0,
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
            "--sub" => a.sub = x.parse().unwrap(),
            "--accesses" => a.accesses = x.parse().unwrap(),
            "--warm" => a.warm = x.parse().unwrap(),
            "--seeds" => a.seeds = x.parse().unwrap(),
            "--backends" => a.backends = x.split(',').map(String::from).collect(),
            "--latency-us" => a.latency_us = x.split(',').map(|y| y.trim().parse().unwrap()).collect(),
            "--link-gbps" => a.link_gbps = x.parse().unwrap(),
            "--stash-run" => a.stash_run = x.parse().unwrap(),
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

/// Backend (a) driven party by party (as `Cluster` does), over delayed channels.
struct ScanParty {
    ram: DpfRam,
    ctx: PartyCtx,
}

struct Scan {
    parties: [ScanParty; 3],
    dealer: Option<TrustedDealer>,
    dealer_bytes: [u64; 3],
    n: usize,
    w: usize,
    rng: ChaCha20Rng,
    latency: Duration,
}

impl Scan {
    fn new(n: usize, w: usize, sub: usize, trusted: bool, seed: u64, latency: Duration) -> Self {
        let seeds = local_pair_seeds(seed);
        let parties = std::array::from_fn(|me| ScanParty { ram: DpfRam::new(RssMem::zeros(me, n, w), ScanConfig { sub_depth: sub, threads: 1 }), ctx: PartyCtx::new(me, seeds[me], local_own_seed(seed, me)) });
        Self { parties, dealer: trusted.then(|| TrustedDealer::new(seed)), dealer_bytes: [0; 3], n, w, rng: ChaCha20Rng::seed_from_u64(seed ^ 0x5ca1), latency }
    }

    fn run3<I: Send, R: Send>(&mut self, inputs: [I; 3], f: impl Fn(&mut ScanParty, &mut DelayChan<MemChan>, I) -> R + Sync) -> [R; 3] {
        let chans = delay_mesh(self.latency);
        let f = &f;
        std::thread::scope(|sc| {
            let hs: Vec<_> = self.parties.iter_mut().zip(chans).zip(inputs).map(|((p, mut ch), inp)| sc.spawn(move || f(p, &mut ch, inp))).collect();
            let mut it = hs.into_iter().map(|h| h.join().expect("party thread panicked"));
            [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
        })
    }

    fn dealt(&mut self, kind: AccessKind) -> Option<[AccessPrep; 3]> {
        let t = self.parties[0].ram.t;
        let (n, w) = (self.n, self.w);
        let d = self.dealer.as_mut()?.deal(t, n, w, kind);
        for (j, p) in d.iter().enumerate() {
            self.dealer_bytes[j] += p.bytes() as u64;
        }
        Some(d)
    }

    fn share(&mut self, v: &[u64]) -> [RssVec; 3] {
        let rng = &mut self.rng;
        share_plain(v, || rng.gen())
    }

    fn read(&mut self, i: u64) {
        let ix = self.share(&[i]);
        let preps = self.dealt(AccessKind::Read);
        let (n, w) = (self.n, self.w);
        let inputs: [(RssWord, Option<AccessPrep>); 3] = {
            let mut pr = preps.map(|p| p.into_iter());
            std::array::from_fn(|j| (ix[j].word(0), pr.as_mut().map(|p| p.next().unwrap())))
        };
        let r = self.run3(inputs, |p, ch, (x, prep)| {
            let prep = match prep {
                Some(p) => p,
                None => dkg::access_preps(&mut p.ctx, ch, &p.ram.g.clone(), p.ram.t, 1, n, w, AccessKind::Read)?.pop().unwrap(),
            };
            p.ram.read_batch(&mut p.ctx, ch, &[x], &[prep])
        });
        for x in r {
            std::hint::black_box(x.expect("scan read"));
        }
    }

    fn write(&mut self, i: u64, v: &[u64]) {
        let ix = self.share(&[i]);
        let vs = self.share(v);
        let preps = self.dealt(AccessKind::Modify);
        let (n, w) = (self.n, self.w);
        let inputs: [(RssWord, RssVec, Option<AccessPrep>); 3] = {
            let mut pr = preps.map(|p| p.into_iter());
            let mut vv = vs.into_iter();
            std::array::from_fn(|j| (ix[j].word(0), vv.next().unwrap(), pr.as_mut().map(|p| p.next().unwrap())))
        };
        let r = self.run3(inputs, |p, ch, (x, v, prep)| {
            let prep = match prep {
                Some(p) => p,
                None => dkg::access_preps(&mut p.ctx, ch, &p.ram.g.clone(), p.ram.t, 1, n, w, AccessKind::Modify)?.pop().unwrap(),
            };
            p.ram.write(&mut p.ctx, ch, x, &v, &prep)
        });
        for x in r {
            x.expect("scan write");
        }
    }

    fn sent(&self) -> [u64; 3] {
        std::array::from_fn(|j| self.parties[j].ctx.stats.sent_bytes)
    }
    fn rounds(&self) -> [u64; 3] {
        std::array::from_fn(|j| self.parties[j].ctx.stats.rounds)
    }
}

struct Stat {
    per_seed: Vec<f64>,
}

impl Stat {
    fn json(&self) -> String {
        let mut v = self.per_seed.clone();
        v.sort_by(|a, b| a.partial_cmp(b).unwrap());
        format!("\"median_s\":{:.6},\"seed_min_s\":{:.6},\"seed_max_s\":{:.6},\"per_seed_s\":{:?}", median(v.clone()), v[0], v[v.len() - 1], v.iter().map(|x| (x * 1e6).round() / 1e6).collect::<Vec<_>>())
    }
}

fn indices(n: usize, seed: u64, k: usize) -> Vec<u64> {
    let mut r = ChaCha20Rng::seed_from_u64(seed ^ 0x1d1c_e5);
    (0..k).map(|_| r.gen::<u64>() & ((1u64 << n) - 1)).collect()
}

fn main() {
    let a = parse();
    if a.stash_run > 0 {
        for &n in &a.n_bits {
            let p = TreeParams { n_bits: n, w: 1, z: a.z, stash: a.stash, pack_bits: a.pack, base_bits: a.base };
            let mut c = TreeCluster::new(p, 1);
            let mut hist = vec![vec![0u64; a.stash + 1]; c.lay.trees.len()];
            let idx = indices(n, 7, a.stash_run);
            let t0 = Instant::now();
            for &i in &idx {
                let sh = c.share_words(&[i]);
                c.access_shared([sh[0][0], sh[1][0], sh[2][0]], [Op::Read, Op::Read, Op::Read]).expect("tree access");
                for (t, o) in c.stash_occupancy().into_iter().enumerate() {
                    hist[t][o] += 1;
                }
            }
            let max: Vec<usize> = hist.iter().map(|h| h.iter().rposition(|&x| x > 0).unwrap_or(0)).collect();
            println!(
                "{{\"mode\":\"stash_run\",\"n_bits\":{n},\"z\":{},\"stash\":{},\"pack_bits\":{},\"base_bits\":{},\"accesses\":{},\"secs\":{:.1},\"max_stash_per_tree\":{max:?},\"hist_per_tree\":{:?}}}",
                a.z,
                a.stash,
                a.pack,
                a.base,
                a.stash_run,
                t0.elapsed().as_secs_f64(),
                hist.iter().map(|h| h[..=max.iter().copied().max().unwrap()].to_vec()).collect::<Vec<_>>()
            );
        }
        return;
    }
    let mem_gbs = mem_bandwidth();
    eprintln!("streaming read bandwidth (3 threads): {mem_gbs:.1} GB/s");
    let link_bps = a.link_gbps * 1e9 / 8.0;
    let mut rows = Vec::new();
    let k = a.warm + a.accesses;
    for &lat_us in &a.latency_us {
        let lat = Duration::from_nanos((lat_us * 1e3) as u64);
        for &n in &a.n_bits {
            for &w in &a.w {
                if a.backends.iter().any(|b| b == "tree") {
                    let p = TreeParams { n_bits: n, w, z: a.z, stash: a.stash, pack_bits: a.pack, base_bits: a.base };
                    let mut st = Stat { per_seed: Vec::new() };
                    let mut last = None;
                    let mut max_stash = 0usize;
                    for seed in 0..a.seeds {
                        let mut c = TreeCluster::new(p, 1000 + seed);
                        c.latency = Some(lat);
                        let mut times = Vec::new();
                        for (j, &i) in indices(n, seed, k).iter().enumerate() {
                            let sh = c.share_words(&[i]);
                            let t = Instant::now();
                            c.access_shared([sh[0][0], sh[1][0], sh[2][0]], [Op::Read, Op::Read, Op::Read]).expect("tree access");
                            if j >= a.warm {
                                times.push(t.elapsed().as_secs_f64());
                            }
                        }
                        max_stash = max_stash.max(c.stash_occupancy().into_iter().max().unwrap());
                        st.per_seed.push(median(times));
                        let online = |x: &[dark_ram::tree::AccessWork; 3]| x.iter().map(|y| y.rounds - y.prep.rounds).collect::<Vec<_>>();
                        let e = c.access_log.last().unwrap().clone();
                        assert!(c.access_log.iter().all(|x| online(x) == online(&e)), "online rounds differ between accesses");
                        last = Some((e, c.lay.ideal(), c.lay.trees.len()));
                    }
                    let (e, ideal, trees) = last.unwrap();
                    let online: Vec<u64> = e.iter().map(|x| x.sent_bytes - x.mpc.deal_bytes - x.prep.bytes).collect();
                    let deal: Vec<u64> = e.iter().map(|x| x.mpc.deal_bytes).collect();
                    let prep: Vec<u64> = e.iter().map(|x| x.prep.bytes).collect();
                    let busiest = e.iter().map(|x| x.sent_bytes).max().unwrap() as f64;
                    let row = format!(
                        "{{\"backend\":\"tree\",\"latency_us\":{lat_us},\"n_bits\":{n},\"w\":{w},\"z\":{},\"stash\":{},\"pack_bits\":{},\"base_bits\":{},\"trees\":{trees},{},\"online_bytes\":{online:?},\"deal_bytes\":{deal:?},\"prep_bytes\":{prep:?},\"online_rounds\":{},\"prep_rounds_max\":{},\"ideal_gates\":{},\"ideal_dcf_evals\":{},\"ideal_dpf_evals\":{},\"ideal_online_rounds\":{},\"reshare_words\":{},\"floor_link_s\":{:.6},\"max_stash_end\":{max_stash}}}",
                        a.z,
                        a.stash,
                        a.pack,
                        a.base,
                        st.json(),
                        e[0].rounds - e[0].prep.rounds,
                        e.iter().map(|x| x.prep.rounds).max().unwrap(),
                        ideal.gates,
                        ideal.dcf_evals,
                        ideal.dpf_evals,
                        ideal.online_rounds,
                        e.iter().map(|x| x.mpc.reshare_words).sum::<u64>(),
                        busiest / link_bps,
                    );
                    println!("{row}");
                    rows.push(row);
                }
                for mode in ["scan-df", "scan-td"] {
                    if !a.backends.iter().any(|b| b == mode) {
                        continue;
                    }
                    for op in ["read", "write"] {
                        let mut st = Stat { per_seed: Vec::new() };
                        let mut last = ([0u64; 3], [0u64; 3], [0u64; 3]);
                        for seed in 0..a.seeds {
                            let mut c = Scan::new(n, w, a.sub, mode == "scan-td", 2000 + seed, lat);
                            let mut times = Vec::new();
                            for (j, &i) in indices(n, seed, k).iter().enumerate() {
                                let (s0, r0, d0) = (c.sent(), c.rounds(), c.dealer_bytes);
                                let t = Instant::now();
                                if op == "read" {
                                    c.read(i);
                                } else {
                                    c.write(i, &vec![j as u64; w]);
                                }
                                if j >= a.warm {
                                    times.push(t.elapsed().as_secs_f64());
                                }
                                let (s1, r1, d1) = (c.sent(), c.rounds(), c.dealer_bytes);
                                last = (std::array::from_fn(|q| s1[q] - s0[q]), std::array::from_fn(|q| r1[q] - r0[q]), std::array::from_fn(|q| d1[q] - d0[q]));
                            }
                            st.per_seed.push(median(times));
                        }
                        let passes = if op == "read" { 16.0 } else { 48.0 };
                        let floor = 3.0 * passes * w as f64 * (1u64 << n) as f64 / (mem_gbs * 1e9);
                        let row = format!(
                            "{{\"backend\":\"{mode}\",\"op\":\"{op}\",\"latency_us\":{lat_us},\"n_bits\":{n},\"w\":{w},\"sub\":{},{},\"sent_bytes\":{:?},\"dealer_bytes\":{:?},\"rounds_max\":{},\"floor_mem_s\":{floor:.6},\"mem_gbs\":{mem_gbs:.2}}}",
                            a.sub,
                            st.json(),
                            last.0,
                            last.2,
                            last.1.iter().max().unwrap(),
                        );
                        println!("{row}");
                        rows.push(row);
                    }
                }
            }
        }
    }
    if let Some(p) = a.json {
        std::fs::write(&p, format!("[\n{}\n]\n", rows.join(",\n"))).expect("write json");
    }
}

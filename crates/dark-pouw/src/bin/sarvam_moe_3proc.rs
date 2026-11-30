// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One MoE layer (Sarvam-30B, `sarvamai/sarvam-30b`) on three custodian OS processes, with the expert-access strategy
//! selectable: `leaky` (opens the routing), `dense` (every expert), `dlsn` (dense linear, sparse nonlinear), `union`
//! (opens the batch's expert union, `dlsn` inside it). The layer, router and strategies are in
//! `sarvam_moe_3proc/moe.rs`; the exact comparison and top-k in `sarvam_moe_3proc/gates.rs`.
//!
//! ## Security model
//! Three custodians, at most one corrupt, actively malicious, security with abort: the model of
//! `bonsai27b_full_layer0_3proc/mpc.rs`, whose authenticated additive `Fp61` shares, verified truncations and splines,
//! Beaver products, coins and zero tests this binary uses unchanged, plus the replicated products of
//! `dark_attention_3proc/rep.rs`. The weights are public (an open model); the client's activations, the routing and
//! the gate weights are secret, except what a strategy opens by design (`leaky`: every token's experts; `union`: the
//! batch's expert union). The client sees only the opened output and its MAC.
//!
//! Usage: `sarvam_moe_3proc [--strategy leaky,dense,dlsn,union] [--t N] [--shape d,f,e,k,fs] [--wseed S]
//! [--sarvam DIR --layer L] [--x-file PATH] [--threads N] [--json PATH] [--tamper CLASS@ID] [--weaken W]
//! [--trunc-bits]`.
//!
//! Wire ring: by default every value lives in two planes, `Z_M = F_p61 x F_m61` (`M = p61 m61`), with the pair-seeded
//! truncation `trunc_rns` and the two-plane spline (`sarvam_moe_3proc/planes.rs`). `--trunc-bits` runs the one-plane
//! `Fp61` path with the bit-dealt truncation and spline (the construction before the two-plane port). `pir` and `oram`
//! have no two-plane construction and refuse to run without `--trunc-bits`.
//! Without `--sarvam` the weights are synthetic (`--shape`, default `256,64,16,4,64`). `--x-file`: `t x d` little-endian
//! `f32` inputs (the post-attention RMSNorm output); default: Gaussian with standard deviation 0.5.

#[allow(dead_code, unused_imports)]
#[path = "bonsai27b_full_layer0_3proc/mpc.rs"]
mod mpc;
#[allow(dead_code)]
#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;
#[allow(dead_code)]
#[path = "dark_custodiand/ops.rs"]
mod ops;
#[allow(dead_code)]
#[path = "dark_attention_3proc/rep.rs"]
mod rep;
#[path = "sarvam_moe_3proc/check.rs"]
mod check;
#[path = "sarvam_moe_3proc/gates.rs"]
mod gates;
#[path = "sarvam_moe_3proc/moe.rs"]
mod moe;
#[path = "sarvam_moe_3proc/oram.rs"]
mod oram;
#[path = "sarvam_moe_3proc/pir.rs"]
mod pir;
#[path = "sarvam_moe_3proc/planes.rs"]
mod planes;
#[path = "sarvam_moe_3proc/reference.rs"]
mod reference;
#[path = "sarvam_moe_3proc/rep_r.rs"]
mod rep_r;
#[path = "sarvam_moe_3proc/weights.rs"]
mod weights;

use moe::{moe_forward, Bounds, ExpertAccess, Tables, FX, FY};
use mpc::ring::{Aw, Fp61, Ring, Zm};
use mpc::Party;
use planes::{ri, MoeRing};
use net::*;
use rep::RepSeeds;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;
use weights::{MoeShape, MoeWeights};

fn urandom32() -> [u8; 32] {
    use std::io::Read;
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

/// The strategy `name` in ring `R`; `pir` and `oram` only at `Fp61` ([`MoeRing::fp61_only_strategy`]).
pub fn strategy<R: MoeRing>(name: &str) -> Result<Box<dyn ExpertAccess<R>>, String> {
    Ok(match name {
        "stub" => Box::new(moe::Stub),
        "leaky" => Box::new(moe::Leaky),
        "dense" => Box::new(moe::Dense),
        "dlsn" => Box::new(moe::Dlsn { cols: None }),
        "union" => Box::new(moe::Union),
        o if o == "pir" || o == "oram" || o.starts_with("oram:") => return R::fp61_only_strategy(o),
        _ => return Err(format!("unknown strategy {name} (leaky, dense, dlsn, union, pir, oram[:s])")),
    })
}

/// `pir` and `oram` at `Fp61`.
pub fn fp61_strategy(name: &str) -> Result<Box<dyn ExpertAccess<Fp61>>, String> {
    Ok(match name {
        "pir" => Box::new(moe::PirExperts::new(urandom32())),
        o if o == "oram" || o.starts_with("oram:") => {
            let s = o.strip_prefix("oram:").map(|v| v.parse::<usize>().map_err(|_| format!("bad shelter size in {o}"))).transpose()?;
            Box::new(oram::Oram::new(s.unwrap_or(16)))
        }
        _ => return Err(format!("{name} is not an Fp61-only strategy")),
    })
}

/// `--trunc-bits`: the bit-dealt truncation and spline over `Fp61` (today's path); default: two planes.
fn trunc_bits(args: &[String]) -> bool {
    args.iter().any(|a| a == "--trunc-bits")
}

/// The public weights a run uses, from the same arguments in the client and every custodian.
fn load_weights(args: &[String]) -> Result<MoeWeights, String> {
    if let Some(dir) = arg(args, "--sarvam") {
        let layer: usize = arg(args, "--layer").unwrap_or("1".into()).parse().map_err(|_| "bad --layer")?;
        MoeWeights::load_sarvam(Path::new(&dir), layer)
    } else {
        let sh = MoeShape::parse(&arg(args, "--shape").unwrap_or("256,64,16,4,64".into()))?;
        let seed: u64 = arg(args, "--wseed").unwrap_or("1".into()).parse().map_err(|_| "bad --wseed")?;
        Ok(MoeWeights::synthetic(sh, seed))
    }
}

/// `--bounds logit,gate,up,act,hw,y` (integer bits of each magnitude; default `Bounds::default()`).
fn bounds(args: &[String]) -> Result<Bounds, String> {
    let Some(s) = arg(args, "--bounds") else { return Ok(Bounds::default()) };
    let v: Vec<u32> = s.split(',').map(|x| x.parse::<u32>().map_err(|_| format!("bad --bounds {s}"))).collect::<Result<_, _>>()?;
    if v.len() != 6 {
        return Err(format!("--bounds {s}: want logit,gate,up,act,hw,y"));
    }
    Ok(Bounds { logit: v[0], gate: v[1], up: v[2], act: v[3], hw: v[4], y: v[5] })
}

/// The weight arguments forwarded to the custodians.
fn weight_args(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for k in ["--sarvam", "--layer", "--shape", "--wseed", "--bounds"] {
        if let Some(v) = arg(args, k) {
            out.push(k.to_string());
            out.push(v);
        }
    }
    if trunc_bits(args) {
        out.push("--trunc-bits".into());
    }
    out
}

// ---------------------------------------------------------------------------------------------------------------
// Custodian
// ---------------------------------------------------------------------------------------------------------------

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().map_err(|_| "bad --custodian")?;
    let dir = PathBuf::from(arg(args, "--dir").ok_or("--dir missing")?);
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    if let Some(spec) = arg(args, "--pir-bench") {
        dark_pouw::par::set_num_threads(threads);
        return pir_custodian(args, id, &dir, threads, &spec);
    }
    if trunc_bits(args) {
        custodian_run::<Fp61>(args, id, &dir, threads)
    } else {
        custodian_run::<Zm>(args, id, &dir, threads)
    }
}

fn custodian_run<R: MoeRing>(args: &[String], id: usize, dir: &Path, threads: usize) -> Result<(), String> {
    let t: usize = arg(args, "--t").ok_or("--t missing")?.parse().map_err(|_| "bad --t")?;
    let mut access = strategy::<R>(&arg(args, "--strategy").ok_or("--strategy missing")?)?;
    dark_pouw::par::set_num_threads(threads);
    let t_load = Instant::now();
    let w = load_weights(args)?;
    let load_ms = t_load.elapsed().as_secs_f64() * 1e3;
    let b = bounds(args)?;
    let tabs = Tables::new(&b);
    let mut net = Mesh::start(id, dir, false).map_err(|e| format!("mesh: {e}"))?;
    let (mut pair, mut rpair) = ([[0u8; 32]; 3], [[0u8; 32]; 3]);
    for j in 0..3 {
        if j == id {
            continue;
        }
        if id < j {
            pair[j] = urandom32();
            rpair[j] = urandom32();
            net.send_to(j, [pair[j], rpair[j]].concat(), Traffic::Offline);
        } else {
            let m = net.recv_from(j, Traffic::Offline);
            pair[j].copy_from_slice(&m[..32]);
            rpair[j].copy_from_slice(&m[32..64]);
        }
    }
    let mut p = Party::new(net, pair, urandom32());
    let mut seeds = RepSeeds { id, pair: rpair, call: 0 };
    p.tamper = arg(args, "--tamper");
    for wk in arg(args, "--weaken").iter().flat_map(|w| w.split(',')) {
        match wk {
            "freivalds" => p.checks.freivalds = false,
            "mac" => p.checks.mac = false,
            "range" => p.checks.range = false,
            _ => return Err(format!("unknown --weaken {wk}")),
        }
    }
    let inp = R::dec(&p.net.client.recv().map_err(|e| e.to_string())?);
    if inp.len() != t * w.sh.d {
        return Err(format!("input share has {} elements, expected {}", inp.len(), t * w.sh.d));
    }
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    if p.net.client.recv().map_err(|e| e.to_string())? != b"GO" {
        return Err("expected GO".into());
    }
    let t_on = Instant::now();
    p.net.set_stage("input");
    let x: Aw<R> = p.auth3_r(&inp);
    let (y, rep) = moe_forward(&mut p, &mut seeds, &tabs, &w, &b, access.as_mut(), &x, t);
    p.stage("output_check");
    let mut yv = y.v.clone();
    if p.fire("output") {
        yv[0] = R::add(yv[0], ri::<R>(1 << FY));
    }
    p.open_to_client_r::<R>("y", FY, &yv);
    p.send_output_macs_r(&y);
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    p.net.set_stage("done");
    let stages: Vec<String> = p
        .net
        .stats
        .iter()
        .map(|(k, s)| format!("\"{k}\":{{\"ms\":{:.2},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{},\"calls\":{}}}", s.ms, s.online_sent, s.offline_sent, s.rounds, s.calls))
        .collect();
    let tot = |f: &dyn Fn(&net::StageStat) -> u64| -> u64 { p.net.stats.iter().map(|(_, s)| f(s)).sum() };
    let opened: Vec<String> = rep.opened_experts.iter().map(|v| format!("{v:?}")).collect();
    let json = format!(
        "{{\"id\":{id},\"ring\":\"{}\",\"threads\":{threads},\"strategy\":\"{}\",\"rns_truncated\":{},\"rns_stat_dist\":{:.4e},\"load_ms\":{load_ms:.1},\"online_ms\":{online_ms:.2},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{},\"spline_gates\":{},\"freivalds_checked\":{},\"opened_experts\":[{}],\"tamper\":{:?},\"tamper_fired\":{},\"stages\":{{{}}}}}",
        R::PATH,
        access.name(),
        p.rns_truncated,
        p.rns_stat_dist,
        tot(&|s| s.online_sent),
        tot(&|s| s.offline_sent),
        tot(&|s| s.rounds),
        p.spline_gates,
        rep.checked,
        opened.join(","),
        p.tamper.clone().unwrap_or_default(),
        p.tamper_fired(),
        stages.join(","),
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

/// `--pir-bench n,width,L`: the deterministic `2^n x width` table every custodian builds.
fn pir_table(n: usize, width: usize) -> Vec<i32> {
    (0..(1usize << n) * width).map(|q| ((q as u64).wrapping_mul(0x9E37_79B9) % 200_003) as i32 - 100_000).collect()
}

fn parse3(spec: &str) -> Result<(usize, usize, usize), String> {
    let v: Vec<usize> = spec.split(',').map(|x| x.parse::<usize>().map_err(|_| format!("bad --pir-bench {spec}"))).collect::<Result<_, _>>()?;
    if v.len() != 3 {
        return Err(format!("--pir-bench {spec}: want n,width,lookups"));
    }
    Ok((v[0], v[1], v[2]))
}

/// One batch of `L` authenticated PIR row lookups (`pir.rs`), output opened to the client with its MAC.
fn pir_custodian(_args: &[String], id: usize, dir: &Path, threads: usize, spec: &str) -> Result<(), String> {
    let (n, width, l) = parse3(spec)?;
    let table = pir_table(n, width);
    let mut net = Mesh::start(id, dir, false).map_err(|e| format!("mesh: {e}"))?;
    let mut pair = [[0u8; 32]; 3];
    for j in 0..3 {
        if j == id {
            continue;
        }
        if id < j {
            pair[j] = urandom32();
            net.send_to(j, pair[j].to_vec(), Traffic::Offline);
        } else {
            pair[j].copy_from_slice(&net.recv_from(j, Traffic::Offline)[..32]);
        }
    }
    let mut p = Party::new(net, pair, urandom32());
    let mut own = Stream::new(&urandom32(), "pir/own", 0);
    let inp = dec_u64(&p.net.client.recv().map_err(|e| e.to_string())?);
    if inp.len() != l {
        return Err(format!("pir bench: {} indices, expected {l}", inp.len()));
    }
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    if p.net.client.recv().map_err(|e| e.to_string())? != b"GO" {
        return Err("expected GO".into());
    }
    let t_on = Instant::now();
    p.net.set_stage("input");
    let idx = p.auth3(&inp);
    p.stage("pir_select");
    let t_sel = Instant::now();
    let (u, rep) = pir::pir_select(&mut p, n, &idx, 0, &mut own);
    let select_ms = t_sel.elapsed().as_secs_f64() * 1e3;
    p.stage("pir_scan");
    let t_scan = Instant::now();
    let mut out = mpc::Au { v: vec![0; l * width], m: vec![0; l * width] };
    if id != 0 {
        for i in 0..l {
            let (ov, om) = pir::scan(&table, width, 1 << n, &u[i]);
            out.v[i * width..(i + 1) * width].copy_from_slice(&ov);
            out.m[i * width..(i + 1) * width].copy_from_slice(&om);
        }
    }
    let scan_ms = t_scan.elapsed().as_secs_f64() * 1e3;
    p.stage("output_check");
    p.open_to_client("rows", 0, &out.v);
    p.send_output_macs(&out);
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    p.net.set_stage("done");
    let tot = |f: &dyn Fn(&net::StageStat) -> u64| -> u64 { p.net.stats.iter().map(|(_, s)| f(s)).sum() };
    let json = format!(
        "{{\"id\":{id},\"threads\":{threads},\"strategy\":\"pir-bench\",\"online_ms\":{online_ms:.2},\"select_ms\":{select_ms:.2},\"scan_ms\":{scan_ms:.2},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{},\"key_bytes\":{},\"stages\":{{}}}}",
        tot(&|s| s.online_sent),
        tot(&|s| s.offline_sent),
        tot(&|s| s.rounds),
        rep.key_bytes,
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

fn pir_bench(args: &[String], spec: &str) -> Result<(), String> {
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let (n, width, l) = parse3(spec)?;
    let mut st = Stream::new(&urandom32(), "pir/client-idx", 0);
    let idx: Vec<i64> = (0..l).map(|_| st.below(1u64 << n) as i64).collect();
    let out = run_procs::<Fp61>(&["--pir-bench".to_string(), spec.to_string()], &idx, l * width, threads, None, None)?;
    let table = pir_table(n, width);
    let want: Vec<i128> = idx.iter().flat_map(|&i| table[i as usize * width..(i as usize + 1) * width].iter().map(|&v| v as i128)).collect();
    let exact = out.y == want;
    println!("pir n={n} width={width} L={l}: rows exact {exact}, client MAC {}, wall {:.1} ms", if out.mac_ok { "ok" } else { "FAIL" }, out.wall_ms);
    for s in &out.stats {
        println!("   custodian {}: select {:.1} ms, scan {:.1} ms, online sent {:.0} B, offline {:.0} B, rounds {}", json_num(s, "id"), json_num(s, "select_ms"), json_num(s, "scan_ms"), json_num(s, "online_sent"), json_num(s, "offline_sent"), json_num(s, "rounds"));
    }
    if let Some(path) = arg(args, "--json") {
        std::fs::write(&path, format!("{{\"n\":{n},\"width\":{width},\"lookups\":{l},\"rows_exact\":{exact},\"client_mac_ok\":{},\"wall_ms\":{:.2},\"custodians\":[{}]}}\n", out.mac_ok, out.wall_ms, out.stats.join(","))).map_err(|e| e.to_string())?;
    }
    if !exact || !out.mac_ok {
        return Err("pir bench: wrong rows or MAC".into());
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------------------------

/// The MAC key from the custodians' `MACS` messages (each sends `Delta_{id+1}`, `Delta_{id+2}`, every plane): every key
/// part must arrive identically from both custodians that hold it.
fn client_delta<R: Ring>(macs: &[Vec<u8>]) -> Option<R::E> {
    let b = R::BYTES;
    if macs.iter().any(|m| m.len() < 4 + 2 * b) {
        return None;
    }
    let parts: Vec<(R::E, R::E)> = macs.iter().map(|m| (R::dec(&m[4..4 + b])[0], R::dec(&m[4 + b..4 + 2 * b])[0])).collect();
    let mut delta = R::zero();
    for j in 0..3 {
        let (from1, from2) = (parts[(j + 1) % 3].1, parts[(j + 2) % 3].0);
        if from1 != from2 {
            return None;
        }
        delta = R::add(delta, from1);
    }
    Some(delta)
}

/// `sum_p m_p = Delta y` for every output element, in every plane.
fn client_mac_check<R: Ring>(y: &[R::E], macs: &[Vec<u8>]) -> bool {
    let Some(delta) = client_delta::<R>(macs) else { return false };
    let shares: Vec<Vec<R::E>> = macs.iter().map(|m| R::dec(&m[4 + 2 * R::BYTES..])).collect();
    if shares.iter().any(|s| s.len() != y.len()) {
        return false;
    }
    (0..y.len()).all(|i| R::add(R::add(shares[0][i], shares[1][i]), shares[2][i]) == R::mul(delta, y[i]))
}

struct Outcome {
    /// the opened output, as integers (centered lift; CRT at `Zm`)
    y: Vec<i128>,
    mac_ok: bool,
    stats: Vec<String>,
    wall_ms: f64,
}

/// Spawn three custodians, send each an additive share of `x`, collect the opened output, its MACs and the stats.
fn run_procs<R: MoeRing>(cargs: &[String], x: &[i64], out_len: usize, threads: usize, tamper: Option<(&str, usize)>, weaken: Option<&str>) -> Result<Outcome, String> {
    let mut s0 = Stream::new(&urandom32(), "client/share0", 0);
    let mut s1 = Stream::new(&urandom32(), "client/share1", 0);
    let mut shares: [Vec<R::E>; 3] = std::array::from_fn(|_| Vec::with_capacity(x.len()));
    for &v in x {
        let (a, b) = (R::rand(&mut s0), R::rand(&mut s1));
        shares[0].push(a);
        shares[1].push(b);
        shares[2].push(R::sub(R::sub(ri::<R>(v as i128), a), b));
    }
    let dir = std::env::temp_dir().join(format!("moe3p-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let errs: Vec<PathBuf> = (0..3).map(|i| dir.join(format!("custodian{i}.err"))).collect();
    let mut children: Vec<Child> = Vec::new();
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(cargs).args(["--threads", &threads.to_string()]);
        if let Some((class, who)) = tamper {
            if who == i {
                c.args(["--tamper", class]);
            }
        }
        if let Some(wk) = weaken {
            c.args(["--weaken", wk]);
        }
        c.stderr(std::fs::File::create(&errs[i]).map_err(|e| e.to_string())?);
        children.push(c.spawn().map_err(|e| e.to_string())?);
    }
    let abort = |children: &mut Vec<Child>, what: String| -> String {
        let mut codes = Vec::new();
        for c in children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            codes.push(c.wait().map(|s| s.code()).unwrap_or(None));
        }
        let tails: Vec<String> = errs.iter().map(|e| std::fs::read_to_string(e).unwrap_or_default().lines().filter(|l| l.contains("panicked") || l.contains("MAC") || l.contains("rror")).take(3).collect::<Vec<_>>().join(" | ")).collect();
        let _ = std::fs::remove_dir_all(&dir);
        format!("CUSTODIAN_ABORT ({what}) exit codes {codes:?} stderr {tails:?}")
    };
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    // Poll the listener: a custodian that exits before connecting (bad arguments, load failure) aborts the run
    // instead of leaving the client in accept() forever.
    listener.set_nonblocking(true).map_err(|e| e.to_string())?;
    for _ in 0..3 {
        let s = loop {
            match listener.accept() {
                Ok((s, _)) => break s,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    if children.iter_mut().any(|c| c.try_wait().ok().flatten().is_some()) {
                        return Err(abort(&mut children, "a custodian exited before connecting".into()));
                    }
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
                Err(e) => return Err(abort(&mut children, format!("accept: {e}"))),
            }
        };
        s.set_nonblocking(false).map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let id = l.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(l);
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    for (i, l) in links.iter_mut().enumerate() {
        if let Err(e) = l.send(&R::enc(&shares[i])) {
            return Err(abort(&mut children, format!("input send: {e}")));
        }
    }
    for l in links.iter_mut() {
        match l.recv() {
            Ok(m) if m == b"READY" => {}
            Ok(_) => return Err(abort(&mut children, "expected READY".into())),
            Err(e) => return Err(abort(&mut children, format!("before READY: {e}"))),
        }
    }
    let t0 = Instant::now();
    for l in links.iter_mut() {
        if let Err(e) = l.send(b"GO") {
            return Err(abort(&mut children, format!("GO: {e}")));
        }
    }
    let recv_all = |links: &mut Vec<Link>| -> Result<Vec<Vec<u8>>, String> { links.iter_mut().map(|l| l.recv().map_err(|e| e.to_string())).collect() };
    let outs = match recv_all(&mut links) {
        Ok(m) => m,
        Err(e) => return Err(abort(&mut children, format!("output: {e}"))),
    };
    let mut y = vec![R::zero(); out_len];
    for m in &outs {
        let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
        let sv = R::dec(&m[8 + tl..]);
        if sv.len() != out_len {
            return Err(abort(&mut children, format!("output share has {} elements, expected {out_len}", sv.len())));
        }
        for (acc, v) in y.iter_mut().zip(sv) {
            *acc = R::add(*acc, v);
        }
    }
    let macs = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"MACS")) => m,
        Ok(_) => return Err(abort(&mut children, "expected MACS".into())),
        Err(e) => return Err(abort(&mut children, format!("MACS: {e}"))),
    };
    let mac_ok = client_mac_check::<R>(&y, &macs);
    let wall_ms = t0.elapsed().as_secs_f64() * 1e3;
    let stats = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"STATS")) => m.iter().map(|x| String::from_utf8_lossy(&x[5..]).to_string()).collect(),
        Ok(_) => return Err(abort(&mut children, "expected STATS".into())),
        Err(e) => return Err(abort(&mut children, format!("STATS: {e}"))),
    };
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            let _ = std::fs::remove_dir_all(&dir);
            return Err(format!("custodian exited with {st}"));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(Outcome { y: y.into_iter().map(R::signed).collect(), mac_ok, stats, wall_ms })
}

fn gauss(s: &mut Stream) -> f64 {
    let u1 = (s.fp() as f64 + 1.0) / (mpc_p61() as f64 + 1.0);
    let u2 = s.fp() as f64 / mpc_p61() as f64;
    (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
}

fn mpc_p61() -> u64 {
    dark_nonlin::field61::P61
}

/// Client inputs at `2^FX`.
fn inputs(args: &[String], t: usize, d: usize) -> Result<Vec<i64>, String> {
    let q = |v: f64| (v * (1u64 << FX) as f64).round() as i64;
    if let Some(path) = arg(args, "--x-file") {
        let raw = std::fs::read(&path).map_err(|e| format!("{path}: {e}"))?;
        if raw.len() < 4 * t * d {
            return Err(format!("{path}: {} bytes, need {} for t = {t}", raw.len(), 4 * t * d));
        }
        Ok(raw[..4 * t * d].chunks_exact(4).map(|c| q(f32::from_le_bytes(c.try_into().unwrap()) as f64)).collect())
    } else {
        let seed: u64 = arg(args, "--xseed").unwrap_or("7".into()).parse().map_err(|_| "bad --xseed")?;
        let mut st = Stream::new(&[seed as u8; 32], "moe/x", seed);
        Ok((0..t * d).map(|_| q(0.5 * gauss(&mut st))).collect())
    }
}

fn bench_main(args: &[String]) -> Result<(), String> {
    if let Some(spec) = arg(args, "--pir-bench") {
        return pir_bench(args, &spec);
    }
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let t: usize = arg(args, "--t").unwrap_or("1".into()).parse().map_err(|_| "bad --t")?;
    let names = arg(args, "--strategy").unwrap_or("leaky,dense,dlsn,union".into());
    let tamper = arg(args, "--tamper");
    let tamper = tamper.as_deref().map(|s| {
        let (c, who) = s.split_once('@').unwrap_or((s, "0"));
        (c, who.parse::<usize>().unwrap_or(0))
    });
    let weaken = arg(args, "--weaken");
    let t_load = Instant::now();
    let w = load_weights(args)?;
    eprintln!("weights loaded in {:.1} s", t_load.elapsed().as_secs_f64());
    let sh = w.sh;
    let x = inputs(args, t, sh.d)?;
    let tu = if trunc_bits(args) { Fp61::TRUNC_ULPS } else { Zm::TRUNC_ULPS };
    let r = reference::reference(&w, &x, t, &Tables::new(&bounds(args)?), tu);
    eprintln!(
        "reference: max |logit| {:.3}, |gate| {:.3}, |up| {:.3}, |act| {:.3}, |y| {:.3}; min routing sum {:.4}; min top-k gap {:.2e}",
        r.maxima[0], r.maxima[1], r.maxima[2], r.maxima[3], r.maxima[4], r.min_sum, r.gap.iter().cloned().fold(f64::INFINITY, f64::min)
    );
    // the stock checkpoint's own router decisions on the same inputs (spikes/sarvam_moe_inputs.py)
    let mut route_check = String::new();
    if let Some(path) = arg(args, "--route-check") {
        let js = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
        let stock = stock_topk(&js).ok_or_else(|| format!("{path}: no stock_topk"))?;
        let mut agree = 0usize;
        let mut close = 0usize;
        for ti in 0..t.min(stock.len()) {
            let mut a = r.sel[ti].clone();
            let mut b = stock[ti].clone();
            a.sort();
            b.sort();
            if a == b {
                agree += 1;
            } else if r.gap[ti] <= 2.0 * r.score_err.max(1e-3) {
                close += 1;
            }
        }
        route_check = format!("{{\"tokens\":{},\"same_set\":{agree},\"differ_within_1e-3_gap\":{close}}}", t.min(stock.len()));
        eprintln!("route check vs the stock router: {route_check}");
    }
    let bias_spread = w.bias.iter().max().unwrap() - w.bias.iter().min().unwrap();
    drop(w); // the custodians load their own copy; the client keeps only the reference
    let mut rows = Vec::new();
    let two = !trunc_bits(args);
    for name in names.split(',').filter(|n| *n != "none") {
        if two {
            strategy::<Zm>(name)?;
        } else {
            strategy::<Fp61>(name)?;
        }
        let mut cargs = weight_args(args);
        cargs.extend(["--t".into(), t.to_string(), "--strategy".into(), name.to_string()]);
        let run = if two { run_procs::<Zm> } else { run_procs::<Fp61> };
        let out = match run(&cargs, &x, t * sh.d, threads, tamper, weaken.as_deref()) {
            Ok(o) => o,
            Err(e) => {
                println!("{name}: {e}");
                rows.push(format!("{{\"strategy\":\"{name}\",\"t\":{t},\"aborted\":{:?}}}", e));
                continue;
            }
        };
        let yf: Vec<f64> = out.y.iter().map(|&v| v as f64 / (1u64 << FY) as f64).collect();
        let err = yf.iter().zip(&r.y).map(|(a, b)| (a - b).abs()).fold(0f64, f64::max);
        let ratio = yf.iter().zip(&r.y).zip(&r.err).map(|((a, b), e)| (a - b).abs() / e).fold(0f64, f64::max);
        let scale = r.y.iter().map(|v| v.abs()).fold(0f64, f64::max);
        println!("{name:>6} t={t}: max |y - ref| {err:.3e} (max |ref| {scale:.3}; worst ratio to the propagated bound {ratio:.3}), client MAC {}, wall {:.1} ms", if out.mac_ok { "ok" } else { "FAIL" }, out.wall_ms);
        for s in &out.stats {
            let ms = json_num(s, "online_ms");
            let sent = json_num(s, "online_sent");
            let rounds = json_num(s, "rounds");
            println!("        custodian {}: online {ms:.1} ms, sent {:.3} MB, rounds {rounds:.0}", json_num(s, "id"), sent / 1e6);
        }
        rows.push(format!("{{\"strategy\":\"{name}\",\"ring\":\"{}\",\"t\":{t},\"max_abs_err\":{err:.4e},\"max_abs_ref\":{scale:.4},\"err_over_bound\":{ratio:.4},\"client_mac_ok\":{},\"wall_ms\":{:.2},\"custodians\":[{}]}}", if two { "zm" } else { "fp61" }, out.mac_ok, out.wall_ms, out.stats.join(",")));
    }
    if let Some(path) = arg(args, "--json") {
        let sel: Vec<String> = r.sel.iter().map(|s| format!("{s:?}")).collect();
        let json = format!("{{\"shape\":\"{}\",\"t\":{t},\"threads\":{threads},\"reference_selection\":[{}],\"bounds\":\"{:?}\",\"bias_spread_q16\":{},\"min_topk_gap\":{:.4e},\"score_err\":{:.3e},\"route_check\":{},\"ref_maxima\":{:?},\"ref_min_route_sum\":{:.4},\"runs\":[{}]}}\n", sh.args(), sel.join(","), bounds(args)?, bias_spread, r.gap.iter().cloned().fold(f64::INFINITY, f64::min), r.score_err, if route_check.is_empty() { "null".to_string() } else { route_check.clone() }, r.maxima, r.min_sum, rows.join(","));
        std::fs::write(&path, json).map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// `"stock_topk": [[..], ..]` from the inputs' JSON.
fn stock_topk(js: &str) -> Option<Vec<Vec<usize>>> {
    let i = js.find("\"stock_topk\":")? + "\"stock_topk\":".len();
    let body = &js[i..];
    let end = body.find("]]")? + 2;
    let inner = body[..end].trim().strip_prefix('[')?.strip_suffix(']')?;
    Some(inner.split("],").map(|row| row.trim().trim_start_matches('[').trim_end_matches(']').split(',').filter_map(|v| v.trim().parse().ok()).collect()).collect())
}

fn json_num(s: &str, key: &str) -> f64 {
    let pat = format!("\"{key}\":");
    s.find(&pat).map(|i| s[i + pat.len()..].chars().take_while(|c| c.is_ascii_digit() || *c == '.' || *c == '-' || *c == 'e').collect::<String>().parse().unwrap_or(f64::NAN)).unwrap_or(f64::NAN)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let res = if args.iter().any(|a| a == "--custodian") { custodian_main(&args) } else { bench_main(&args) };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
#[path = "sarvam_moe_3proc/tests.rs"]
mod tests;

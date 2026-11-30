// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Secret-weight product `Y = X W^T` on three custodian OS processes with the weight 3-of-3 additively shared and
//! the Beaver correlation from the matrix-triple PCG (`dark_nonlin::matpcg`, weight layout), for up to two
//! corrupt custodians. The client (this process) is the input owner, the model owner and the PCG's trusted dealer.
//!
//! Protocol, block size `b = 2^m`, `X` padded to `T x k'` and `W^T` to `k' x n'` with `k' = 2^{e_i} b`,
//! `n' = 2^{e_j} b`; slot `(i, j)` is the `b x b` block of `W^T` at inner slice `i`, column block `j`:
//! - **Setup, once per weight.** The client sends custodian `p` its additive share `W_p` (slot layout) and its
//!   right samples. Custodian `p` computes `B_p = Psi(x_R^p)` and sends `E_p = W_p - B_p` to both peers; everyone
//!   sums `E = W - B` (`|W|` elements per custodian per peer, once).
//! - **Offline, per batch.** The dealer runs Gen with the weight's right samples and sends each custodian its key
//!   (left samples and point-function keys). Custodian `p` expands its rows of `A_{p,i}` and `C_{p,i,j}` and
//!   forms `M_p[:, j] = sum_i (A_{p,i} E_{i,j} + C_{p,i,j})`.
//! - **Online.** The client sends additive shares `X_p`; custodian `p` sends `D_p = X_p - A_p` to both peers,
//!   `D = sum_q D_q`, and `Y_p = D W_p + M_p` goes to the client. `sum_p Y_p = D W + A E + A B = X W^T`.
//!
//! Security model: two of three custodians may be corrupt, **semi-honest**; the dealer is trusted. Each custodian
//! sees its weight share (uniform), `E = W - B` (uniform: `B` has a pseudorandom honest share), its key, and
//! `D = X - A` (uniform: `A` has a pseudorandom honest share). Nothing here detects a deviating custodian: a wrong
//! `D_p`, `E_p` or `Y_p` changes `Y`. Malicious security (MAC-checked `D` and `E`, a Freivalds check of `Y`) is
//! not built.
//!
//! Usage: `pcg_weights_3proc [--configs "T,K,N;..."] [--m 6] [--c 2] [--t 64] [--json PATH]`.

#![allow(dead_code, unused_imports)]

#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;

use dark_nonlin::field61::{fp61_add, fp61_neg, fp61_sub, P61};
use dark_nonlin::matpcg::{expand_weights, gen3_with_right, right_value, rows_mm_acc, sample_right, sparse_from_bytes, sparse_to_bytes, ExpandTimes, Params, PartyKey, Public};
use net::*;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

fn urandom32() -> [u8; 32] {
    use std::io::Read;
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

fn fp_from_i64(v: i64) -> u64 {
    if v >= 0 { v as u64 % P61 } else { fp61_neg((-v) as u64 % P61) }
}

fn fp_signed(v: u64) -> i64 {
    if v > P61 / 2 { -((P61 - v) as i64) } else { v as i64 }
}

/// One product's shapes and PCG parameters.
#[derive(Clone, Debug)]
struct Cfg {
    t: usize,
    k: usize,
    n: usize,
    m: usize,
    c: usize,
    w: usize,
}

impl Cfg {
    fn parse(s: &str, m: usize, c: usize, w: usize) -> Result<Self, String> {
        let v: Vec<usize> = s.split(',').map(|x| x.trim().parse::<usize>().map_err(|_| format!("bad dims {s:?}"))).collect::<Result<_, _>>()?;
        if v.len() != 3 || v.contains(&0) {
            return Err(format!("dims want T,K,N, got {s:?}"));
        }
        let cfg = Self { t: v[0], k: v[1], n: v[2], m, c, w };
        if cfg.t > cfg.b() {
            return Err(format!("T = {} exceeds the block size {} (one batch slot per run)", cfg.t, cfg.b()));
        }
        cfg.params().validate()?;
        Ok(cfg)
    }
    fn spec(&self) -> String {
        format!("{},{},{}", self.t, self.k, self.n)
    }
    fn b(&self) -> usize {
        1 << self.m
    }
    fn ei(&self) -> usize {
        self.k.div_ceil(self.b()).next_power_of_two().trailing_zeros() as usize
    }
    fn ej(&self) -> usize {
        self.n.div_ceil(self.b()).next_power_of_two().trailing_zeros() as usize
    }
    fn kp(&self) -> usize {
        self.b() << self.ei()
    }
    fn np(&self) -> usize {
        self.b() << self.ej()
    }
    fn params(&self) -> Params {
        Params::weights(self.m, self.ej(), self.ei(), 0, self.c, self.w)
    }
}

/// `W` (`n x k`, row-major) to the slot layout of `W^T`, zero-padded: slot `(i << e_j) | j`, entry `[u][v]` is
/// `W[j b + v][i b + u]`.
fn weight_slots(cfg: &Cfg, w: &[i64]) -> Vec<u64> {
    let (b, ej) = (cfg.b(), cfg.ej());
    let mut out = vec![0u64; cfg.kp() * cfg.np()];
    for i in 0..1 << cfg.ei() {
        for j in 0..1 << ej {
            let base = ((i << ej) | j) * b * b;
            for u in 0..b {
                for v in 0..b {
                    let (row, col) = (j * b + v, i * b + u);
                    if row < cfg.n && col < cfg.k {
                        out[base + u * b + v] = fp_from_i64(w[row * cfg.k + col]);
                    }
                }
            }
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------------
// Custodian
// ------------------------------------------------------------------------------------------------------

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().map_err(|_| "bad --custodian")?;
    let dir = PathBuf::from(arg(args, "--dir").ok_or("--dir missing")?);
    let num = |k: &str| arg(args, k).ok_or(format!("{k} missing")).and_then(|s| s.parse::<usize>().map_err(|e| e.to_string()));
    let cfg = Cfg::parse(&arg(args, "--dims").ok_or("--dims missing")?, num("--m")?, num("--c")?, num("--t")?)?;
    let p = cfg.params();
    let (b, ej, ni, nj) = (cfg.b(), cfg.ej(), 1usize << cfg.ei(), 1usize << cfg.ej());
    let (bb, t) = (b * b, cfg.t);
    let mut net = Mesh::start(id, &dir, false).map_err(|e| format!("mesh: {e}"))?;
    let recv = |net: &mut Mesh| net.client.recv().map_err(|e| e.to_string());

    // Setup: public seed, right samples, weight share; B_p, E = W - B.
    net.set_stage("pcg_setup");
    let t_setup = Instant::now();
    let seed: [u8; 16] = recv(&mut net)?.try_into().map_err(|_| "public seed must be 16 bytes")?;
    let pb = Public::new(p, seed);
    let (e_right, used) = sparse_from_bytes(&p, &recv(&mut net)?).ok_or("malformed right samples")?;
    let _ = used;
    let w_p = dec_u64(&recv(&mut net)?);
    if w_p.len() != p.len() || w_p.iter().any(|&v| v >= P61) {
        return Err(format!("weight share has {} elements, expected {}", w_p.len(), p.len()));
    }
    let b_p = right_value(&pb, &e_right);
    let e_p: Vec<u64> = w_p.iter().zip(&b_p).map(|(w, b)| fp61_sub(*w, *b)).collect();
    let peers: Vec<usize> = (0..3).filter(|&q| q != id).collect();
    let got = net.exchange(peers.iter().map(|&q| (q, enc_u64(&e_p))).collect(), &peers, Traffic::Offline);
    let mut e = e_p;
    for g in &got {
        let v = dec_u64(g);
        if v.len() != e.len() {
            return Err("peer E share has the wrong length".into());
        }
        e.iter_mut().zip(v).for_each(|(a, x)| *a = fp61_add(*a, x));
    }
    let setup_ms = t_setup.elapsed().as_secs_f64() * 1e3;
    net.client.send(b"READY").map_err(|e| e.to_string())?;

    // Offline: this batch's key, expansion, M_p.
    net.set_stage("pcg_offline");
    let t_off = Instant::now();
    let key_bytes = recv(&mut net)?;
    let key = PartyKey::from_bytes(&pb, e_right, &key_bytes).ok_or("malformed PCG key")?;
    if key.id != id {
        return Err("PCG key addressed to another custodian".into());
    }
    let mut tm = ExpandTimes::default();
    let t0 = Instant::now();
    let wt = expand_weights(&pb, &key, &b_p, t, &mut tm);
    let expand_ms = t0.elapsed().as_secs_f64() * 1e3;
    let tb = t * b;
    let t0 = Instant::now();
    let mut m_p = vec![0u64; nj * tb];
    for j in 0..nj {
        let mj = &mut m_p[j * tb..(j + 1) * tb];
        for i in 0..ni {
            let l = (i << ej) | j;
            mj.iter_mut().zip(&wt.c[l * tb..(l + 1) * tb]).for_each(|(a, x)| *a = fp61_add(*a, *x));
            rows_mm_acc(t, b, 1, |_| &wt.a[i * tb..(i + 1) * tb], |_| &e[l * bb..(l + 1) * bb], mj);
        }
    }
    let m_ms = t0.elapsed().as_secs_f64() * 1e3;
    let offline_ms = t_off.elapsed().as_secs_f64() * 1e3;
    drop(e);
    net.client.send(b"OFFLINE").map_err(|e| e.to_string())?;

    // Online: D = X - A opened among the custodians, Y_p = D W_p + M_p.
    net.set_stage("pcg_input");
    let x_p = dec_u64(&recv(&mut net)?);
    if x_p.len() != ni * tb {
        return Err(format!("input share has {} elements, expected {}", x_p.len(), ni * tb));
    }
    let t_on = Instant::now();
    net.set_stage("pcg_open_d");
    let d_p: Vec<u64> = x_p.iter().zip(&wt.a).map(|(x, a)| fp61_sub(*x, *a)).collect();
    let got = net.exchange(peers.iter().map(|&q| (q, enc_u64(&d_p))).collect(), &peers, Traffic::Online);
    let mut d = d_p;
    for g in &got {
        let v = dec_u64(g);
        if v.len() != d.len() {
            return Err("peer D share has the wrong length".into());
        }
        d.iter_mut().zip(v).for_each(|(a, x)| *a = fp61_add(*a, x));
    }
    net.set_stage("pcg_product");
    let t0 = Instant::now();
    let mut y = m_p;
    for j in 0..nj {
        let yj = &mut y[j * tb..(j + 1) * tb];
        for i in 0..ni {
            let l = (i << ej) | j;
            rows_mm_acc(t, b, 1, |_| &d[i * tb..(i + 1) * tb], |_| &w_p[l * bb..(l + 1) * bb], yj);
        }
    }
    let product_ms = t0.elapsed().as_secs_f64() * 1e3;
    net.set_stage("pcg_output");
    net.client.send(&enc_u64(&y)).map_err(|e| e.to_string())?;
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    net.set_stage("done");
    let sum = |f: &dyn Fn(&StageStat) -> u64| -> u64 { net.stats.iter().filter(|(k, _)| k.starts_with("pcg_")).map(|(_, s)| f(s)).sum() };
    let (on, off, rounds) = (sum(&|s| s.online_sent), sum(&|s| s.offline_sent), sum(&|s| s.rounds));
    let json = format!(
        "{{\"id\":{id},\"setup_ms\":{setup_ms:.1},\"offline_ms\":{offline_ms:.1},\"expand_ms\":{expand_ms:.1},\"m_ms\":{m_ms:.1},\"online_ms\":{online_ms:.1},\"product_ms\":{product_ms:.1},\
\"expand_split_s\":{{\"sparse_dense\":{:.3},\"spfss\":{:.3},\"psi\":{:.3},\"matmul\":{:.3}}},\"key_bytes_received\":{},\"weight_share_bytes_held\":{},\"online_sent_total\":{on},\"offline_sent_total\":{off},\"rounds_total\":{rounds}}}",
        tm.sparse_dense, tm.spfss, tm.psi, tm.matmul, key_bytes.len(), 8 * w_p.len()
    );
    net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

// ------------------------------------------------------------------------------------------------------
// Client (input owner, model owner, dealer)
// ------------------------------------------------------------------------------------------------------

struct Run {
    mismatches: usize,
    gen_ms: f64,
    online_ms: f64,
    custodians: Vec<String>,
}

fn run(cfg: &Cfg) -> Result<Run, String> {
    let p = cfg.params();
    let (b, ni, nj, t) = (cfg.b(), 1usize << cfg.ei(), 1usize << cfg.ej(), cfg.t);
    let tb = t * b;
    let mut rng = Stream::new(&urandom32(), "client/pcg/values", 0);
    let int8 = |s: &mut Stream, len: usize| -> Vec<i64> { (0..len).map(|_| s.below(255) as i64 - 127).collect() };
    let x = int8(&mut rng, t * cfg.k);
    let w = int8(&mut rng, cfg.n * cfg.k);
    // Exact reference Y = X W^T.
    let mut yref = vec![0i64; t * cfg.n];
    for r in 0..t {
        for o in 0..cfg.n {
            yref[r * cfg.n + o] = (0..cfg.k).map(|c| x[r * cfg.k + c] * w[o * cfg.k + c]).sum();
        }
    }
    // Weight shares (slot layout), input shares (inner-slice blocks of T x b), PCG setup.
    let ws = weight_slots(cfg, &w);
    let share3 = |v: &[u64], label: &str| -> [Vec<u64>; 3] {
        let (mut s0, mut s1) = (Stream::new(&urandom32(), label, 0), Stream::new(&urandom32(), label, 1));
        let mut out: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(v.len()));
        for &x in v {
            let (a, c) = (s0.fp(), s1.fp());
            out[0].push(a);
            out[1].push(c);
            out[2].push(fp61_sub(fp61_sub(x, a), c));
        }
        out
    };
    let w_sh = share3(&ws, "client/pcg/w");
    drop(ws);
    let mut xb = vec![0u64; ni * tb];
    for i in 0..ni {
        for r in 0..t {
            for u in 0..b {
                if i * b + u < cfg.k {
                    xb[i * tb + r * b + u] = fp_from_i64(x[r * cfg.k + i * b + u]);
                }
            }
        }
    }
    let x_sh = share3(&xb, "client/pcg/x");
    let mut ps = Stream::new(&urandom32(), "client/pcg/public", 0);
    let public_seed = ps.seed16();
    let pb = Public::new(p, public_seed);
    let right = sample_right(&p, ps.seed16());
    let t0 = Instant::now();
    let keys = gen3_with_right(&pb, &right, Stream::new(&urandom32(), "client/pcg/dealer", 0).seed16()).map_err(|_| "cuckoo placement failed; rerun".to_string())?;
    let key_msgs: Vec<Vec<u8>> = keys.iter().map(|k| k.to_bytes()).collect();
    let gen_ms = t0.elapsed().as_secs_f64() * 1e3;
    drop(keys);

    let dir = std::env::temp_dir().join(format!("pcg3p-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let errs: Vec<PathBuf> = (0..3).map(|i| dir.join(format!("custodian{i}.err"))).collect();
    let mut children: Vec<Child> = Vec::new();
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(["--dims", &cfg.spec(), "--m", &cfg.m.to_string(), "--c", &cfg.c.to_string(), "--t", &cfg.w.to_string()]);
        c.stderr(std::fs::File::create(&errs[i]).map_err(|e| e.to_string())?);
        children.push(c.spawn().map_err(|e| e.to_string())?);
    }
    let abort = |children: &mut Vec<Child>, what: String| -> String {
        for c in children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            let _ = c.wait();
        }
        let tails: Vec<String> = errs.iter().map(|e| std::fs::read_to_string(e).unwrap_or_default().lines().rev().take(3).collect::<Vec<_>>().join(" | ")).collect();
        let _ = std::fs::remove_dir_all(&dir);
        format!("CUSTODIAN_ABORT ({what}) stderr {tails:?}")
    };
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = listener.accept().map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let id = l.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(l);
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    let expect = |links: &mut Vec<Link>, tag: &[u8]| -> Result<(), String> {
        for l in links.iter_mut() {
            if l.recv().map_err(|e| e.to_string())? != tag {
                return Err(format!("expected {}", String::from_utf8_lossy(tag)));
            }
        }
        Ok(())
    };
    for (i, l) in links.iter_mut().enumerate() {
        let sent = l.send(&public_seed).and_then(|_| l.send(&sparse_to_bytes(&right[i]))).and_then(|_| l.send(&enc_u64(&w_sh[i])));
        if let Err(e) = sent {
            return Err(abort(&mut children, format!("setup send: {e}")));
        }
    }
    drop(w_sh);
    if let Err(e) = expect(&mut links, b"READY") {
        return Err(abort(&mut children, e));
    }
    for (i, l) in links.iter_mut().enumerate() {
        if let Err(e) = l.send(&key_msgs[i]) {
            return Err(abort(&mut children, format!("key send: {e}")));
        }
    }
    if let Err(e) = expect(&mut links, b"OFFLINE") {
        return Err(abort(&mut children, e));
    }
    let t_on = Instant::now();
    for (i, l) in links.iter_mut().enumerate() {
        if let Err(e) = l.send(&enc_u64(&x_sh[i])) {
            return Err(abort(&mut children, format!("input send: {e}")));
        }
    }
    let mut ysum = vec![0u64; nj * tb];
    for l in links.iter_mut() {
        let v = match l.recv() {
            Ok(m) => dec_u64(&m),
            Err(e) => return Err(abort(&mut children, format!("output: {e}"))),
        };
        if v.len() != ysum.len() {
            return Err(abort(&mut children, format!("output share has {} elements, expected {}", v.len(), ysum.len())));
        }
        ysum.iter_mut().zip(v).for_each(|(a, x)| *a = fp61_add(*a, x));
    }
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    let mut stats = Vec::new();
    for l in links.iter_mut() {
        match l.recv() {
            Ok(m) if m.starts_with(b"STATS") => stats.push(String::from_utf8_lossy(&m[5..]).to_string()),
            _ => return Err(abort(&mut children, "expected STATS".into())),
        }
    }
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            let _ = std::fs::remove_dir_all(&dir);
            return Err(format!("custodian exited with {st}"));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    // Y block j holds T x b: entry [r][v] is output column j b + v.
    let mut mismatches = 0;
    for r in 0..t {
        for o in 0..cfg.n {
            let (j, v) = (o / b, o % b);
            if fp_signed(ysum[j * tb + r * b + v]) != yref[r * cfg.n + o] {
                mismatches += 1;
            }
        }
    }
    Ok(Run { mismatches, gen_ms, online_ms, custodians: stats })
}

fn bench_main(args: &[String]) -> Result<(), String> {
    let num = |k: &str, d: usize| arg(args, k).map(|s| s.parse::<usize>().expect(k)).unwrap_or(d);
    let (m, c, w) = (num("--m", 6), num("--c", 2), num("--t", 64));
    let specs = arg(args, "--configs").unwrap_or_else(|| "48,256,512".into());
    let mut rows = Vec::new();
    let mut all_ok = true;
    for spec in specs.split(';') {
        let cfg = Cfg::parse(spec, m, c, w)?;
        let r = run(&cfg)?;
        all_ok &= r.mismatches == 0;
        println!(
            "T {} K {} N {} (padded {} x {}), b {}, (c, t) = ({c}, {w}): dealer {:.0} ms, client-seen online {:.1} ms, mismatches {}",
            cfg.t, cfg.k, cfg.n, cfg.kp(), cfg.np(), cfg.b(), r.gen_ms, r.online_ms, r.mismatches
        );
        for s in &r.custodians {
            println!("  {s}");
        }
        rows.push(format!(
            "{{\"t\":{},\"k\":{},\"n\":{},\"k_pad\":{},\"n_pad\":{},\"b\":{},\"c\":{c},\"w\":{w},\"dealer_ms\":{:.1},\"online_ms\":{:.1},\"mismatches\":{},\"custodians\":[{}]}}",
            cfg.t, cfg.k, cfg.n, cfg.kp(), cfg.np(), cfg.b(), r.gen_ms, r.online_ms, r.mismatches, r.custodians.join(",")
        ));
    }
    if let Some(path) = arg(args, "--json") {
        std::fs::write(&path, format!("{{\"bench\":\"pcg_weights_3proc\",\"threads\":1,\"runs\":[{}]}}\n", rows.join(","))).map_err(|e| e.to_string())?;
        eprintln!("wrote {path}");
    }
    if all_ok { Ok(()) } else { Err("output mismatches".into()) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let res = if args.iter().any(|a| a == "--custodian") { custodian_main(&args) } else { bench_main(&args) };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

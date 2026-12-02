// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Secret-weight products on three custodian OS processes: `Y_j = X W_j^T` for a secret activation `X` (`T x K`) and
//! secret weights `W_j` (`N_j x K`), with the weights 2-of-3 replicated-shared by their owner
//! (`bonsai27b_full_layer0_3proc/rss.rs`; security model there).
//!
//! The client (this process) is both the input owner and the model owner: it draws INT8 `X` and `W_j`, deals each
//! `W_j` once (setup, before the online clock starts), sends 3-way additive shares of `X`, and checks the opened `Y`
//! entry by entry against the exact integer product, and its MAC. Per custodian: `auth3` of the input, one
//! [`Party::rss_matmul`] per weight inside one [`RssBatch`], the batch's Freivalds check, then the output opening.
//!
//! Usage: `rss_weights_3proc [--threads N] [--configs "T,K,N1+N2+..;..."] [--suite-dims "T,K,N1+.."] [--json PATH]`.
//! The suite runs each deviation class with the real checks (must abort) and with `--weaken freivalds` (must
//! complete with a wrong `Y`).

#![allow(dead_code, unused_imports)]

use dark_pouw as protocol_api;
#[path = "bonsai27b_full_layer0_3proc/mpc.rs"]
mod mpc;
#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;

use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use mpc::rss::{RssBatch, RssDeal, RssWeight};
use mpc::{fp_from_i128, fp_signed, Au, Party, TAMPER_DELTA};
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

/// `T,K,N1+N2+...`
#[derive(Clone, Debug)]
struct Dims {
    t: usize,
    k: usize,
    ns: Vec<usize>,
}

impl Dims {
    fn parse(s: &str) -> Result<Self, String> {
        let p: Vec<&str> = s.split(',').map(str::trim).collect();
        if p.len() != 3 {
            return Err(format!("dims want T,K,N1+N2+.., got {s:?}"));
        }
        let num = |x: &str| x.parse::<usize>().map_err(|_| format!("bad dims {s:?}"));
        let ns = p[2].split('+').map(num).collect::<Result<Vec<_>, _>>()?;
        let d = Self { t: num(p[0])?, k: num(p[1])?, ns };
        if d.t == 0 || d.k == 0 || d.ns.is_empty() || d.ns.contains(&0) {
            return Err(format!("dims must be positive, got {s:?}"));
        }
        Ok(d)
    }
    fn spec(&self) -> String {
        format!("{},{},{}", self.t, self.k, self.ns.iter().map(|n| n.to_string()).collect::<Vec<_>>().join("+"))
    }
    fn n_out(&self) -> usize {
        self.ns.iter().sum()
    }
}

// ------------------------------------------------------------------------------------------------------
// Custodian
// ------------------------------------------------------------------------------------------------------

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().map_err(|_| "bad --custodian")?;
    let dir = PathBuf::from(arg(args, "--dir").ok_or("--dir missing")?);
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let dims = Dims::parse(&arg(args, "--dims").ok_or("--dims missing")?)?;
    dark_pouw::par::set_num_threads(threads);
    let t_setup = Instant::now();
    let mut net = Mesh::start(id, &dir, false).map_err(|e| format!("mesh: {e}"))?;
    let mut pair = [[0u8; 32]; 3];
    for j in 0..3 {
        if j == id {
            continue;
        }
        if id < j {
            pair[j] = urandom32();
            net.send_to(j, pair[j].to_vec(), Traffic::Offline);
        } else {
            pair[j].copy_from_slice(&net.recv_from(j, Traffic::Offline));
        }
    }
    let mut p = Party::new(net, pair, urandom32());
    #[cfg(feature = "fault-injection")]
    { p.tamper = arg(args, "--tamper"); }
    #[cfg(feature = "fault-injection")]
    for w in arg(args, "--weaken").iter().flat_map(|w| w.split(',')) {
        match w {
            "freivalds" => p.checks.freivalds = false,
            "mac" => p.checks.mac = false,
            "rss_mask" => p.checks.rss_mask = false,
            _ => return Err(format!("unknown --weaken {w}")),
        }
    }
    // Weights from the owner (setup).
    let mut weights = Vec::with_capacity(dims.ns.len());
    for &n in &dims.ns {
        let msg = p.net.client.recv().map_err(|e| e.to_string())?;
        let w = RssWeight::from_message(&msg)?;
        if (w.n, w.k) != (n, dims.k) {
            return Err(format!("weight message is {} x {}, expected {n} x {}", w.n, w.k, dims.k));
        }
        weights.push(w);
    }
    let setup_ms = t_setup.elapsed().as_secs_f64() * 1e3;
    let weight_bytes: usize = weights.iter().map(|w| 16 * w.w.len()).sum();
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    let x = dec_u64(&p.net.client.recv().map_err(|e| e.to_string())?)?;
    if x.len() != dims.t * dims.k {
        return Err(format!("input share has {} elements, expected {}", x.len(), dims.t * dims.k));
    }
    let t_on = Instant::now();
    p.net.set_stage("rss_input_auth3");
    let x = p.auth3(&x);
    p.net.set_stage("rss_products");
    let t_prod = Instant::now();
    let mut batch = RssBatch::new(&mut p);
    let mut ys = Vec::with_capacity(weights.len());
    for w in &weights {
        ys.push(batch.matmul(&mut p, &x, w, dims.t));
    }
    let products_ms = t_prod.elapsed().as_secs_f64() * 1e3;
    p.net.set_stage("rss_freivalds");
    let t_ver = Instant::now();
    let report = batch.verify(&mut p);
    let checked = report.checked;
    let curious = report.curious_delta.map(|d| format!("\"{d}\"")).unwrap_or("null".into());
    let verify_ms = t_ver.elapsed().as_secs_f64() * 1e3;
    p.net.set_stage("rss_output");
    let mut y = Au { v: Vec::new(), m: Vec::new() };
    for yj in &ys {
        y.extend(yj);
    }
    let mut yv = y.v.clone();
    if p.fire("output") {
        yv[0] = fp61_add(yv[0], TAMPER_DELTA);
    }
    p.open_to_client("y", 0, &yv);
    p.send_output_macs(&y);
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    p.net.set_stage("done");
    let stages: Vec<String> = p
        .net
        .stats
        .iter()
        .map(|(k, s)| format!("\"{k}\":{{\"ms\":{:.1},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{}}}", s.ms, s.online_sent, s.offline_sent, s.rounds))
        .collect();
    let on: u64 = p.net.stats.iter().filter(|(k, _)| k.starts_with("rss_")).map(|(_, s)| s.online_sent).sum();
    let off: u64 = p.net.stats.iter().filter(|(k, _)| k.starts_with("rss_")).map(|(_, s)| s.offline_sent).sum();
    let rounds: u64 = p.net.stats.iter().filter(|(k, _)| k.starts_with("rss_")).map(|(_, s)| s.rounds).sum();
    #[cfg(feature = "fault-injection")]
    let delta1_test = if id == 0 && args.iter().any(|v| v == "--compare-test-key") {
        format!(",\"delta1_test\":{}", p.key_part(1))
    } else { String::new() };
    #[cfg(not(feature = "fault-injection"))]
    let delta1_test = "";
    let json = format!(
        "{{\"id\":{id},\"threads\":{threads},\"setup_ms\":{setup_ms:.1},\"weight_share_bytes_held\":{weight_bytes},\"online_ms\":{online_ms:.1},\"products_ms\":{products_ms:.1},\"verify_ms\":{verify_ms:.1},\
\"products_checked\":{checked},\"curious_delta\":{curious},\"online_sent_total\":{on},\"offline_sent_total\":{off},\"rounds_total\":{rounds},\"checks\":{{\"mac\":{},\"freivalds\":{}}},\"tamper\":{:?},\"tamper_fired\":{},\"stages\":{{{}}}{delta1_test}}}",
        p.checks.mac,
        p.checks.freivalds,
        p.tamper.clone().unwrap_or_default(),
        p.tamper_fired(),
        stages.join(","),
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

// ------------------------------------------------------------------------------------------------------
// Client (input and model owner)
// ------------------------------------------------------------------------------------------------------

fn client_mac_check(y: &[u64], macs: &[Vec<u8>]) -> bool {
    mpc::client_verify_output_macs_r::<mpc::ring::Fp61>(y, macs)
}

fn int8_matrix(s: &mut Stream, len: usize) -> Vec<i64> {
    (0..len).map(|_| s.below(255) as i64 - 127).collect()
}

struct Run {
    /// `Delta_1` as custodian 0 reports it in its output MAC message.
    #[cfg(feature = "fault-injection")]
    delta1: u64,
    online_ms: f64,
    setup_ms: f64,
    wall_ms: f64,
    mismatches: usize,
    client_mac_ok: bool,
    custodians: Vec<String>,
}

fn json_num(s: &str, key: &str) -> f64 {
    let pat = format!("\"{key}\":");
    let i = s.find(&pat).unwrap_or_else(|| panic!("stats lack {key}")) + pat.len();
    let e = s[i..].find(|c: char| !(c.is_ascii_digit() || c == '.' || c == '-' || c == 'e')).map(|e| i + e).unwrap_or(s.len());
    s[i..e].parse().unwrap_or_else(|_| panic!("stats {key} not numeric"))
}

/// One client + 3 custodian-process run. `Err("CUSTODIAN_ABORT ...")` when a custodian aborts (its stderr tail is
/// included), `Err("CLIENT_MAC_REJECT")` when the output MAC fails and MAC checks are not weakened.
fn run(dims: &Dims, threads: usize, tamper: Option<(&str, usize)>, weaken: Option<&str>) -> Result<Run, String> {
    #[cfg(not(feature = "fault-injection"))]
    if tamper.is_some() || weaken.is_some() {
        return Err("diagnostic flags require fault-injection".into());
    }
    let (t, k) = (dims.t, dims.k);
    assert!((k as f64) * 127.0 * 127.0 < (P61 / 2) as f64);
    let mut rng = Stream::new(&urandom32(), "client/rss/values", 0);
    let x = int8_matrix(&mut rng, t * k);
    let ws: Vec<Vec<i64>> = dims.ns.iter().map(|&n| int8_matrix(&mut rng, n * k)).collect();
    // Exact reference Y_j = X W_j^T, concatenated per token-major block of each product.
    let mut yref = Vec::with_capacity(t * dims.n_out());
    for (w, &n) in ws.iter().zip(&dims.ns) {
        for r in 0..t {
            for j in 0..n {
                yref.push((0..k).map(|c| x[r * k + c] * w[j * k + c]).sum::<i64>());
            }
        }
    }
    let t_deal = Instant::now();
    let deals: Vec<RssDeal> = ws.iter().zip(&dims.ns).map(|(w, &n)| RssDeal::new(&w.iter().map(|&v| fp_from_i128(v as i128)).collect::<Vec<_>>(), n, k, [urandom32(), urandom32()])).collect();
    let deal_ms = t_deal.elapsed().as_secs_f64() * 1e3;
    drop(ws);
    let mut s0 = Stream::new(&urandom32(), "client/rss/share0", 0);
    let mut s1 = Stream::new(&urandom32(), "client/rss/share1", 0);
    let mut sh: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(t * k));
    for &v in &x {
        let (a, b) = (s0.fp(), s1.fp());
        sh[0].push(a);
        sh[1].push(b);
        sh[2].push(fp61_sub(fp61_sub(fp_from_i128(v as i128), a), b));
    }
    let dir = std::env::temp_dir().join(format!("rss3p-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let t_wall = Instant::now();
    let mut children: Vec<Child> = Vec::new();
    let errs: Vec<PathBuf> = (0..3).map(|i| dir.join(format!("custodian{i}.err"))).collect();
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(["--dims", &dims.spec(), "--threads", &threads.to_string()]);
        #[cfg(feature = "fault-injection")]
        if i == 0 && tamper == Some(("rss_curious", 1)) { c.arg("--compare-test-key"); }
        #[cfg(feature = "fault-injection")]
        if let Some((class, who)) = tamper {
            if who == i {
                c.args(["--tamper", class]);
            }
        }
        #[cfg(feature = "fault-injection")]
        if let Some(w) = weaken {
            c.args(["--weaken", w]);
        }
        c.stderr(std::fs::File::create(&errs[i]).map_err(|e| e.to_string())?);
        children.push(c.spawn().map_err(|e| e.to_string())?);
    }
    let cleanup = |dir: &Path| {
        let _ = std::fs::remove_dir_all(dir);
    };
    let abort = |children: &mut Vec<Child>, what: String| -> String {
        let mut codes = Vec::new();
        for c in children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            codes.push(c.wait().map(|s| s.code()).unwrap_or(None));
        }
        let tails: Vec<String> = errs.iter().map(|e| std::fs::read_to_string(e).unwrap_or_default().lines().filter(|l| l.contains("panicked") || l.contains("failed") || l.contains("TAMPER") || l.contains("Error")).take(3).collect::<Vec<_>>().join(" | ")).collect();
        cleanup(&dir);
        format!("CUSTODIAN_ABORT ({what}) exit codes {codes:?} stderr {tails:?}")
    };
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = listener.accept().map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let id = l.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(l);
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    let t_setup = Instant::now();
    for (i, l) in links.iter_mut().enumerate() {
        for d in &deals {
            if let Err(e) = l.send(&d.message(i)) {
                return Err(abort(&mut children, format!("weight send: {e}")));
            }
        }
    }
    drop(deals);
    for l in links.iter_mut() {
        match l.recv() {
            Ok(m) if m == b"READY" => {}
            Ok(_) => return Err(abort(&mut children, "custodian sent something other than READY".into())),
            Err(e) => return Err(abort(&mut children, format!("before READY: {e}"))),
        }
    }
    let setup_ms = deal_ms + t_setup.elapsed().as_secs_f64() * 1e3;
    let t_online = Instant::now();
    for (i, l) in links.iter_mut().enumerate() {
        if let Err(e) = l.send(&enc_u64(&sh[i])) {
            return Err(abort(&mut children, format!("input send: {e}")));
        }
    }
    let recv_all = |links: &mut Vec<Link>| -> Result<Vec<Vec<u8>>, String> { links.iter_mut().map(|l| l.recv().map_err(|e| e.to_string())).collect() };
    let outs = match recv_all(&mut links) {
        Ok(m) => m,
        Err(e) => return Err(abort(&mut children, format!("output: {e}"))),
    };
    let mut y = vec![0u64; t * dims.n_out()];
    for m in &outs {
        let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
        if &m[4..4 + tl] != b"y" {
            return Err(abort(&mut children, "unexpected opening tag".into()));
        }
        let sv = wire_value(dec_u64(&m[8 + tl..]));
        if sv.len() != y.len() {
            return Err(abort(&mut children, format!("output share has {} elements, expected {}", sv.len(), y.len())));
        }
        for (acc, v) in y.iter_mut().zip(sv) {
            *acc = fp61_add(*acc, v);
        }
    }
    let macs = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"MAC2")) => m,
        Ok(_) => return Err(abort(&mut children, "expected MAC2".into())),
        Err(e) => return Err(abort(&mut children, format!("MAC2: {e}"))),
    };
    let client_mac_ok = client_mac_check(&y, &macs);
    let online_ms = t_online.elapsed().as_secs_f64() * 1e3;
    let stats = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"STATS")) => m.iter().map(|x| String::from_utf8_lossy(&x[5..]).to_string()).collect::<Vec<_>>(),
        Ok(_) => return Err(abort(&mut children, "expected STATS".into())),
        Err(e) => return Err(abort(&mut children, format!("STATS: {e}"))),
    };
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            cleanup(&dir);
            return Err(format!("custodian exited with {st}"));
        }
    }
    let wall_ms = t_wall.elapsed().as_secs_f64() * 1e3;
    cleanup(&dir);
    let mismatches = y.iter().zip(&yref).filter(|(&f, &e)| fp_signed(f) != e as i128).count();
    let mac_checked = !weaken.unwrap_or("").split(',').any(|w| w == "mac");
    if mac_checked && !client_mac_ok {
        return Err("CLIENT_MAC_REJECT".into());
    }
    #[cfg(feature = "fault-injection")]
    let delta1 = serde_json::from_str::<serde_json::Value>(&stats[0]).map_err(|e| e.to_string())?
        .get("delta1_test").and_then(|v| v.as_u64()).unwrap_or(0);
    Ok(Run { #[cfg(feature = "fault-injection")] delta1, online_ms, setup_ms, wall_ms, mismatches, client_mac_ok, custodians: stats })
}

/// Deviation classes: (tamper class, deviating custodian, what it does).
#[cfg(feature = "fault-injection")]
const CLASSES: [(&str, usize, &str); 4] = [
    ("rss_local", 1, "adds 2^8 to one entry of its local product share before authenticating it"),
    ("rss_forward", 2, "forwards its re-randomized activation share with 2^8 added to one entry"),
    ("rss_weight_copy", 0, "computes with W_p[0] + 2^8 (and S_p accordingly) and uses the same wrong copy in the check"),
    ("rss_weight_copy_product", 2, "computes with W_p[0] + 2^8 (and S_p accordingly) and checks with the dealt copy"),
];

#[cfg(feature = "fault-injection")]
fn diagnostic_suite(suite_dims: &Dims, threads: usize) -> Result<(Vec<String>, bool), String> {
    // Deviation suite: the real checker must abort through a custodian's MAC-stream comparison (the zero test feeds
    // it); with the Freivalds check disabled the same deviation must complete with a wrong Y that the client's
    // output MAC check accepts (the deviation is authenticated by auth3, so only the Freivalds check sees it).
    let fired = |r: &Run| r.custodians.iter().any(|c| c.contains("\"tamper_fired\":true"));
    let mut suite = Vec::new();
    let mut all_ok = true;
    for (class, who, what) in CLASSES {
        let strong = run(suite_dims, threads, Some((class, who)), None);
        let strong_by_check = matches!(&strong, Err(e) if e.starts_with("CUSTODIAN_ABORT") && e.contains("MAC check with custodian"));
        let weak = run(suite_dims, threads, Some((class, who)), Some("freivalds"));
        let (weak_ok, weak_fired, weak_mism, weak_mac) = match &weak {
            Ok(w) => (true, fired(w), w.mismatches, w.client_mac_ok),
            Err(_) => (false, false, 0, false),
        };
        let ok = strong_by_check && weak_ok && weak_fired && weak_mism > 0 && weak_mac;
        all_ok &= ok;
        println!(
            "{class} (custodian {who}): real checker {}; without the Freivalds check {} with {weak_mism} wrong Y entries, client MAC {weak_mac} -> {}",
            if strong_by_check { "REJECTS by check".to_string() } else { format!("{:?}", strong.as_ref().err()) },
            if weak_ok { "accepts" } else { "rejects" },
            if ok { "ok" } else { "FAIL" }
        );
        suite.push(format!(
            "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker_rejects_by_check\":{strong_by_check},\"real_outcome\":{:?},\"weakened\":\"freivalds\",\"weakened_accepts\":{weak_ok},\"weakened_fired\":{weak_fired},\"weakened_wrong_entries\":{weak_mism},\"weakened_client_mac_ok\":{weak_mac},\"ok\":{ok}}}",
            strong.as_ref().err().cloned().unwrap_or_else(|| "ACCEPTED".into()),
        ));
    }
    // Detection-only row: a deviation inside the check (the product is honest) must make the real checker abort by
    // a check, with no wrong output to compare (there is no weakened run: without the check the deviation never runs).
    let inside = run(suite_dims, threads, Some(("rss_check_wr", 2)), None);
    let inside_ok = matches!(&inside, Err(e) if e.starts_with("CUSTODIAN_ABORT") && e.contains("MAC check with custodian"));
    all_ok &= inside_ok;
    println!("rss_check_wr (custodian 2 shifts its share of W^T r inside the check): real checker {} -> {}", if inside_ok { "REJECTS by check" } else { "does not reject by check" }, if inside_ok { "ok" } else { "FAIL" });
    suite.push(format!(
        "{{\"class\":\"rss_check_wr\",\"custodian\":2,\"deviation\":\"adds 2^8 to its value share of W^T r inside the check (product honest)\",\"real_checker_rejects_by_check\":{inside_ok},\"real_outcome\":{:?},\"ok\":{inside_ok}}}",
        inside.as_ref().err().cloned().unwrap_or_else(|| "ACCEPTED".into())
    ));
    // Privacy row: custodian 1, honest but curious, solves the shares of `W^T r` it receives from custodian 0 in the
    // check for its own missing key part. With the hand-off re-randomized the candidate must miss `Delta_1`; with
    // the 7ee5127 hand-off (`--weaken rss_mask`) it must hit it exactly.
    let cand = |r: &Run| -> Option<u64> {
        let c = &r.custodians[1];
        let i = c.find("\"curious_delta\":\"")? + 17;
        c[i..].split('"').next()?.parse().ok()
    };
    let masked = run(suite_dims, threads, Some(("rss_curious", 1)), None)?;
    let unmasked = run(suite_dims, threads, Some(("rss_curious", 1)), Some("rss_mask"))?;
    let (cm, cu) = (cand(&masked), cand(&unmasked));
    let masked_hides = cm.is_some() && cm != Some(masked.delta1);
    let unmasked_leaks = cu == Some(unmasked.delta1);
    let privacy_ok = masked_hides && unmasked_leaks && masked.mismatches == 0 && unmasked.mismatches == 0;
    all_ok &= privacy_ok;
    println!(
        "rss_curious (custodian 1 solves the check's hand-off for Delta_1): re-randomized hand-off {}; 7ee5127 hand-off (--weaken rss_mask) {} -> {}",
        if masked_hides { "key not recovered" } else { "KEY RECOVERED" },
        if unmasked_leaks { "key recovered exactly" } else { "not recovered" },
        if privacy_ok { "ok" } else { "FAIL" }
    );
    suite.push(format!(
        "{{\"class\":\"rss_curious\",\"custodian\":1,\"deviation\":\"none (honest but curious): solves the received shares of W^T r for its missing key part Delta_1\",\"masked_candidate_equals_delta1\":{},\"weakened\":\"rss_mask\",\"unmasked_candidate_equals_delta1\":{unmasked_leaks},\"ok\":{privacy_ok}}}",
        !masked_hides
    ));
    Ok((suite, all_ok))
}

fn bench_main(args: &[String]) -> Result<(), String> {
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let json_path = arg(args, "--json").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/rss_weights_3proc.json"));
    let configs: Vec<Dims> = match arg(args, "--configs") {
        Some(s) => s.split(';').map(Dims::parse).collect::<Result<_, _>>()?,
        None => vec![Dims::parse("16,5120,10240+6144")?, Dims::parse("16,5120,17408+17408")?, Dims::parse("16,17408,5120")?],
    };
    let suite_dims = Dims::parse(&arg(args, "--suite-dims").unwrap_or_else(|| "4,256,96+64".into()))?;
    let per = |r: &Run, key: &str| -> Vec<f64> { r.custodians.iter().map(|c| json_num(c, key)).collect() };
    let fmt = |v: &[f64]| v.iter().map(|x| format!("{x:.0}")).collect::<Vec<_>>().join(",");
    let mut rows = Vec::new();
    println!("{:>28} {:>10} {:>10} {:>10} {:>30} {:>9} {:>5}", "T,K,N", "online ms", "prod ms", "verify ms", "online sent per custodian (B)", "rounds", "mism");
    for d in &configs {
        let r = run(d, threads, None, None)?;
        if r.mismatches != 0 || !r.client_mac_ok {
            return Err(format!("honest run {}: {} wrong entries, client MAC {}", d.spec(), r.mismatches, r.client_mac_ok));
        }
        let (on, rd, pm, vm) = (per(&r, "online_sent_total"), per(&r, "rounds_total"), per(&r, "products_ms"), per(&r, "verify_ms"));
        let mx = |v: &[f64]| v.iter().cloned().fold(0.0, f64::max);
        println!("{:>28} {:>10.1} {:>10.1} {:>10.1} {:>30} {:>9} {:>5}", d.spec(), r.online_ms, mx(&pm), mx(&vm), fmt(&on), fmt(&rd), r.mismatches);
        // Payload the protocol moves per custodian, from the shapes (elements of 8 bytes, frame headers excluded):
        // input auth3 T K, forward T K and output auth3 T N per product, the check's coin seeds and the
        // inner-product correlation (O(sum K)); never a term in N K.
        let weight_elems: usize = d.ns.iter().map(|n| n * d.k).sum();
        rows.push(format!(
            "{{\"dims\":\"{}\",\"T\":{},\"K\":{},\"N\":[{}],\"weight_elements\":{weight_elems},\"online_ms\":{:.1},\"setup_ms\":{:.1},\"wall_ms\":{:.1},\"mismatches\":{},\"client_mac_ok\":{},\
\"online_sent_per_custodian\":[{}],\"rounds_per_custodian\":[{}],\"products_ms_per_custodian\":[{}],\"verify_ms_per_custodian\":[{}],\"custodians\":[{}]}}",
            d.spec(), d.t, d.k, d.ns.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(","), r.online_ms, r.setup_ms, r.wall_ms, r.mismatches, r.client_mac_ok,
            fmt(&on), fmt(&rd), fmt(&pm), fmt(&vm), r.custodians.join(","),
        ));
    }
    #[cfg(feature = "fault-injection")]
    let (suite, all_ok) = diagnostic_suite(&suite_dims, threads)?;
    #[cfg(not(feature = "fault-injection"))]
    let (suite, all_ok) = (Vec::<String>::new(), true);
    let json = format!(
        "{{\n\"benchmark\":\"rss_weights_3proc\",\n\"computation\":\"Y_j = X W_j^T over Fp61, X (T x K) and every W_j (N_j x K) secret, random INT8 entries, exact integer check by the client\",\n\
\"protocol\":\"3 custodian OS processes over UnixStream, at most one actively malicious, abort; weights 2-of-3 replicated (owner deals once, setup); auth3 of the input; per product: zero-shared re-randomization and forwarding of the activation share, local cross-term product, zero-shared auth3 of the output; one batched Freivalds check per batch (commit-reveal coin, one Beaver inner product, one zero test, MAC flush) before the output opening\",\n\
\"threads_per_custodian\":{threads},\n\"notes\":[\"online_ms runs from the first input byte sent to the client MAC verdict; setup (dealing, weight transfer, PRG expansion) is excluded and reported as setup_ms\",\"bytes include 8-byte frame headers\",\"single machine, Unix sockets: add rounds x RTT for a network\"],\n\
\"runs\":[\n{}\n],\n\"suite_dims\":\"{}\",\n\"suite\":[\n{}\n]\n}}\n",
        rows.join(",\n"),
        suite_dims.spec(),
        suite.join(",\n"),
    );
    std::fs::write(&json_path, json).map_err(|e| e.to_string())?;
    println!("wrote {}", json_path.display());
    if all_ok { Ok(()) } else { Err("rss suite: a deviation class was not rejected by the real checker or not accepted without it".into()) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if net::fault_flags_disabled(&args) {
        eprintln!("diagnostic flags require the fault-injection feature");
        std::process::exit(2);
    }
    let res = if args.iter().any(|a| a == "--custodian") { custodian_main(&args) } else { bench_main(&args) };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `Ternary Bonsai 2.5 27B` full layer 0 (Gated-DeltaNet + SwiGLU) on three custodian OS processes.
//!
//! The client (this process) tokenizes a real chat-templated prompt with the pack's BPE tokenizer, looks up
//! the real embedding rows, splits them into additive `Fp61` shares and sends one share to each of three
//! custodian processes (`--custodian i`, self-exec), which form a `UnixStream` mesh and evaluate
//! `Embedding -> RMSNorm -> Gated-DeltaNet -> residual -> RMSNorm -> SwiGLU -> residual` on shares
//! ([`layer::run_block`]). Every byte on every socket is counted. The client reconstructs the output and
//! compares it with the `f64` reference forward of the same weights.
//!
//! - Mode A: every projection is evaluated by each custodian on its own share (8 `u8 x s8` byte-limb planes,
//!   0 bytes); products and nonlinearities use dealer-assisted 3PC with one-round vector-payload `DPF` splines.
//!   Every wire carries a MAC share ([`mpc::Au`]); every opening is MAC-checked in a batched per-stage check,
//!   Beaver correlations are sacrificed, and the client checks the output MAC before accepting `y`.
//! - Mode B: as Mode A, but `out_proj` is outsourced to a fourth OS process (miner) as a `Q5` Matrix-LWE
//!   `Dark-PoUW` job ([`modeb`]).
//!
//! Usage: `bonsai27b_full_layer0_3proc [--mode a|b|both] [--threads N] [--t N] [--trace] [--dealer-free] [--json PATH]`
//! (`--dealer-free`: spline masks and `DPF` keys from `dark_nonlin::dpf_dkg3`, see `bonsai27b_full_layer0_3proc/dealerfree.rs`)
//! `bonsai27b_full_layer0_3proc --suite [--t N] [--json PATH]` runs the malicious-custodian suite: one OS-process
//! run per deviation class with the real checks, and one with the checks it targets disabled.
//! Model directory: `$BONSAI27B_DIR`, else `$HOME/hfhss/models/Ternary-Bonsai-2.5-27B`.

#[path = "bonsai27b_full_layer0_3proc/layer.rs"]
mod layer;
#[path = "bonsai27b_full_layer0_3proc/model.rs"]
mod model;
#[path = "bonsai27b_full_layer0_3proc/modeb.rs"]
mod modeb;
#[path = "bonsai27b_full_layer0_3proc/mpc.rs"]
mod mpc;
#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;

use dark_nonlin::field61::{fp61_add, fp61_sub, P61};
use dark_pouw::bonsai_ternary_pouw::{signed_fwht_f32, Dec5Plan, IntWeight, HADAMARD_BLOCK};
use model::*;
use mpc::{fp_from_i128, fp_signed, Party, TAMPER_DELTA};
use net::*;
use std::collections::BTreeMap;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

const CALIB: &str = "Calibration text for public activation bounds: The quick brown fox jumps over the lazy dog while a committee of engineers reviews quarterly budgets, renewable energy contracts, and the maintenance schedule for regional rail lines, then drafts a memo summarizing risks, open questions, and next steps for each department.";

fn urandom32() -> [u8; 32] {
    use std::io::Read;
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

fn model_dir() -> PathBuf {
    std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B"))
}

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

// ------------------------------------------------------------------------------------------------------
// Custodian
// ------------------------------------------------------------------------------------------------------

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().unwrap();
    let dir = PathBuf::from(arg(args, "--dir").unwrap());
    let mode_b = arg(args, "--mode").as_deref() == Some("b");
    let trace = args.iter().any(|a| a == "--trace");
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(3);
    let fb: u32 = arg(args, "--fb").map(|s| s.parse().unwrap()).unwrap_or(10);
    dark_pouw::par::set_num_threads(threads);
    let t_off = Instant::now();
    let mut net = Mesh::start(id, &dir, mode_b).map_err(|e| format!("mesh: {e}"))?;
    // Pairwise seeds: the lower id samples and sends (setup traffic, not visible to the client).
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
    p.tamper_onehot = args.iter().any(|a| a == "--tamper-onehot") && id == 0;
    p.tamper = arg(args, "--tamper");
    p.dealer_free = args.iter().any(|a| a == "--dealer-free");
    for w in arg(args, "--weaken").iter().flat_map(|w| w.split(',')) {
        match w {
            "mac" => p.checks.mac = false,
            "sacrifice" => p.checks.sacrifice = false,
            "dual" => p.checks.dual = false,
            "range" => p.checks.range = false,
            _ => return Err(format!("unknown --weaken {w}")),
        }
    }
    let m = Layer0::load(&model_dir())?;
    let plan = layer::Plan::new(&m);
    // Preprocessing (input-independent, before the client's input exists): the public token count fixes the
    // spline schedule.
    let t_pub: usize = arg(args, "--tokens").ok_or("--tokens missing")?.parse().map_err(|_| "bad --tokens")?;
    let t_pre = Instant::now();
    if p.dealer_free {
        p.net.set_stage("preprocess");
        p.preprocess_splines(&layer::spline_schedule(&plan, t_pub));
    }
    let preprocess_ms = t_pre.elapsed().as_secs_f64() * 1e3;
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    // Client input: t, then this custodian's share of x0.
    let hdr = p.net.client.recv().map_err(|e| e.to_string())?;
    let t = u64::from_le_bytes(hdr[..8].try_into().unwrap()) as usize;
    assert_eq!(t, t_pub, "client input does not match the preprocessed token count");
    let x0 = dec_u64(&hdr[8..]);
    assert_eq!(x0.len(), t * D);
    let mut mb = if mode_b { Some(modeb::ModeBCustodian::new(&p, &m.out, fb, t)) } else { None };
    drop(m);
    let offline_ms = t_off.elapsed().as_secs_f64() * 1e3;
    // Self-check of the limb GEMM against the exact i128 sum on a few entries of this share.
    let xr = layer::rotate(&x0.iter().map(|&v| v).collect::<Vec<_>>()[..t.min(2) * D].to_vec(), t.min(2), &plan.gate.signs);
    let probe = plan.gate.gemm(&xr, t.min(2));
    for &(r, j) in &[(0usize, 0usize), (0, 1234), (t.min(2) - 1, 17407)] {
        assert_eq!(probe[r * plan.gate.n + j], plan.gate.entry_ref(&xr, r, j), "limb GEMM self-check");
    }
    let t_on = Instant::now();
    p.net.set_stage("input_auth");
    let x0a = p.auth3(&x0);
    let y = {
        let mut hook = |pp: &mut Party, gr: &mpc::Au, tt: usize| mb.as_mut().unwrap().run(pp, gr, tt);
        let h: layer::OutProjHook = if mode_b { Some(&mut hook) } else { None };
        layer::run_block(&mut p, &plan, &x0a, t, trace, h)
    };
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    let mut yv = y.v.clone();
    if p.fire("output") {
        yv[0] = fp61_add(yv[0], TAMPER_DELTA);
    }
    p.open_to_client("y", layer::FX, &yv);
    p.send_output_macs(&y);
    let peer = p.net.peer_bytes();
    let stages: Vec<String> = p
        .net
        .stats
        .iter()
        .map(|(k, s)| format!("\"{k}\":{{\"ms\":{:.1},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{}}}", s.ms, s.online_sent, s.offline_sent, s.rounds))
        .collect();
    let mbj = mb.as_ref().map(|m| format!(",\"mode_b\":{{\"hint_bytes\":{},\"offline_ms\":{:.1},\"fb\":{},\"delta_bits\":{},\"fail_log2\":{:.1}}}", m.hint_bytes, m.offline_ms, m.fb, m.plan.jr.delta_bits, m.plan.fail_log2)).unwrap_or_default();
    let json = format!(
        "{{\"id\":{id},\"threads\":{threads},\"offline_ms\":{offline_ms:.1},\"online_ms\":{online_ms:.1},\"spline_gates_as_any_role\":{},\"one_hot_checked_gates_as_evaluator\":{},\
\"mac_checked_openings\":{},\"sacrifice_residuals\":{},\"reauthenticated_elements\":{},\"tamper\":{:?},\"tamper_fired\":{},\"dealer_free\":{},\"preprocess_ms\":{preprocess_ms:.1},\"dkg_ms\":{:.1},\
\"aes_backend\":\"{:?}\",\"peer_bytes\":[{}],\"client_bytes\":{{\"sent\":{},\"recv\":{}}},\"stages\":{{{}}}{mbj}}}",
        p.spline_gates,
        p.one_hot_gates,
        p.mac_checked,
        p.sacrificed,
        p.reauthed,
        p.tamper.clone().unwrap_or_default(),
        p.tamper_fired(),
        p.dealer_free,
        p.dkg_ms,
        p.ggm.backend(),
        peer.iter().map(|(s, r)| format!("{{\"sent\":{s},\"recv\":{r}}}")).collect::<Vec<_>>().join(","),
        p.net.client.sent,
        p.net.client.recv,
        stages.join(","),
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

// ------------------------------------------------------------------------------------------------------
// Client
// ------------------------------------------------------------------------------------------------------

struct ModeResult {
    mode: String,
    wall_ms: f64,
    /// From sending the input shares to receiving every custodian's output and stats.
    online_wall_ms: f64,
    cos_y: f64,
    max_abs_err_y: f64,
    y: Vec<f32>,
    client_mac_ok: Option<bool>,
    stage_cos: Vec<(String, f64)>,
    custodians: Vec<String>,
    miner: Option<String>,
}

fn decode(v: u64, frac: u32) -> f64 {
    fp_signed(v) as f64 / (2f64).powi(frac as i32)
}

/// Reference tensor for a traced stage, in the layout the custodians open.
fn ref_stage(r: &RefOut, name: &str) -> Option<Vec<f32>> {
    let t = r.t;
    Some(match name {
        "xn1" => r.xn1.clone(),
        "qkv" => r.qkv.clone(),
        "conv_act" => r.conv_act.clone(),
        "qkn" => (0..t).flat_map(|i| r.q[i * KEY_DIM..(i + 1) * KEY_DIM].iter().chain(&r.k[i * KEY_DIM..(i + 1) * KEY_DIM]).copied().collect::<Vec<_>>()).collect(),
        "beta" => r.beta.clone(),
        "g" => r.g.clone(),
        "core" => r.core.clone(),
        "gated" => r.gated.clone(),
        "attn" => r.attn.clone(),
        "h1" => r.h1.clone(),
        "xn2" => r.xn2.clone(),
        "gate" => r.gate.clone(),
        "act" => r.act.clone(),
        "down" => r.down.clone(),
        "y" => r.y.clone(),
        _ => return None,
    })
}

/// One deviation for a run: the class (see [`mpc::Party::fire`] sites), the custodian that deviates, and which
/// checks every custodian runs (`None`: all; `Some("mac" | "sacrifice")`: that check disabled, client check
/// disabled with `mac`).
#[derive(Clone, Default)]
struct RunCfg {
    tamper_onehot: bool,
    /// Multiplies the client's input embedding when nonzero (an honest but out-of-calibration input).
    input_scale: f64,
    /// Spline correlations from `dark_nonlin::dpf_dkg3` instead of the dealer.
    dealer_free: bool,
    tamper: Option<(String, usize)>,
    weaken: Option<String>,
}

/// Client-side output check: `Delta_i` must agree between its two holders, and `sum_p m_p = Delta sum_p y_p`.
fn client_mac_check(y: &[u64], macs: &[Vec<u8>]) -> bool {
    let parsed: Vec<(u64, u64, Vec<u64>)> = macs.iter().map(|m| (u64::from_le_bytes(m[4..12].try_into().unwrap()), u64::from_le_bytes(m[12..20].try_into().unwrap()), dec_u64(&m[20..]))).collect();
    let mut delta = 0u64;
    for j in 0..3 {
        // Holder j + 1 reports (Delta_{j+2}, Delta_j); holder j + 2 reports (Delta_j, Delta_{j+1}).
        let (from1, from2) = (parsed[(j + 1) % 3].1, parsed[(j + 2) % 3].0);
        if from1 != from2 {
            return false;
        }
        delta = fp61_add(delta, from1);
    }
    if parsed.iter().any(|p| p.2.len() != y.len()) {
        return false;
    }
    (0..y.len()).all(|i| fp61_add(fp61_add(parsed[0].2[i], parsed[1].2[i]), parsed[2].2[i]) == dark_nonlin::field61::fp61_mul(delta, y[i]))
}

/// Set by `--suite --dealer-free`: every suite run uses the dealer-free spline correlations.
static SUITE_DEALER_FREE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn run_mode(mode: &str, threads: usize, trace: bool, x0: &[f32], t: usize, r: &RefOut, fb: u32, cfg: &RunCfg) -> Result<ModeResult, String> {
    let cfg = &RunCfg { dealer_free: cfg.dealer_free || SUITE_DEALER_FREE.load(std::sync::atomic::Ordering::Relaxed), ..cfg.clone() };
    let dir = std::env::temp_dir().join(format!("b3p-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut children: Vec<Child> = Vec::new();
    let t_wall = Instant::now();
    if mode == "b" {
        children.push(Command::new(&exe).args(["--miner", "--dir"]).arg(&dir).args(["--threads", &threads.to_string()]).spawn().map_err(|e| e.to_string())?);
    }
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(["--mode", mode, "--threads", &threads.to_string(), "--fb", &fb.to_string(), "--tokens", &t.to_string()]);
        if trace {
            c.arg("--trace");
        }
        if cfg.tamper_onehot {
            c.arg("--tamper-onehot");
        }
        if cfg.dealer_free {
            c.arg("--dealer-free");
        }
        if let Some((class, who)) = &cfg.tamper {
            if *who == i {
                c.args(["--tamper", class]);
            }
        }
        if let Some(w) = &cfg.weaken {
            c.args(["--weaken", w]);
        }
        children.push(c.spawn().map_err(|e| e.to_string())?);
    }
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = listener.accept().map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let id = l.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(l);
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    // Every custodian finishes its preprocessing before the input exists.
    for l in links.iter_mut() {
        let r = l.recv().map_err(|e| format!("CUSTODIAN_ABORT before READY: {e}"))?;
        if r != b"READY" {
            return Err("custodian sent something other than READY".into());
        }
    }
    let t_online = Instant::now();
    // Share x0 at 2^24.
    let mut s0 = Stream::new(&urandom32(), "client/share0", 0);
    let mut s1 = Stream::new(&urandom32(), "client/share1", 0);
    let mut sh: [Vec<u64>; 3] = [Vec::with_capacity(t * D), Vec::with_capacity(t * D), Vec::with_capacity(t * D)];
    for &v in x0.iter().take(t * D) {
        let sc = if cfg.input_scale != 0.0 { cfg.input_scale } else { 1.0 };
        let xv = fp_from_i128((v as f64 * sc * (1u64 << layer::FX) as f64).round() as i128);
        let (a, b) = (s0.fp(), s1.fp());
        sh[0].push(a);
        sh[1].push(b);
        sh[2].push(fp61_sub(fp61_sub(xv, a), b));
    }
    for (i, l) in links.iter_mut().enumerate() {
        let mut msg = (t as u64).to_le_bytes().to_vec();
        msg.extend_from_slice(&enc_u64(&sh[i]));
        l.send(&msg).map_err(|e| e.to_string())?;
    }
    // Receive traced openings, the output, and stats.
    let online_wall_ms: f64;
    let mut stage_cos = Vec::new();
    let mut stats = vec![String::new(); 3];
    let (mut cos_y, mut max_err) = (0f64, 0f64);
    let mut y_field: Vec<u64> = Vec::new();
    let mut y_f32: Vec<f32> = Vec::new();
    let mut client_mac_ok = None;
    loop {
        let msgs: Result<Vec<Vec<u8>>, _> = links.iter_mut().map(|l| l.recv()).collect();
        let Ok(msgs) = msgs else {
            // A custodian aborted: stop the processes this client started (by their own handles), report it.
            let mut codes = Vec::new();
            for c in children.iter_mut() {
                if c.try_wait().ok().flatten().is_none() {
                    let _ = c.kill();
                }
                codes.push(c.wait().map(|s| s.code()).unwrap_or(None));
            }
            let _ = std::fs::remove_dir_all(&dir);
            return Err(format!("CUSTODIAN_ABORT exit codes {codes:?}"));
        };
        if msgs[0].starts_with(b"MACS") {
            let ok = client_mac_check(&y_field, &msgs);
            client_mac_ok = Some(ok);
            continue;
        }
        if msgs[0].starts_with(b"STATS") {
            for (i, m) in msgs.iter().enumerate() {
                stats[i] = String::from_utf8_lossy(&m[5..]).to_string();
            }
            online_wall_ms = t_online.elapsed().as_secs_f64() * 1e3;
            break;
        }
        let parse = |m: &[u8]| -> (String, u32, Vec<u64>) {
            let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
            let tag = String::from_utf8_lossy(&m[4..4 + tl]).to_string();
            let frac = u32::from_le_bytes(m[4 + tl..8 + tl].try_into().unwrap());
            (tag, frac, dec_u64(&m[8 + tl..]))
        };
        let parts: Vec<_> = msgs.iter().map(|m| parse(m)).collect();
        let (tag, frac) = (parts[0].0.clone(), parts[0].1);
        let field: Vec<u64> = (0..parts[0].2.len()).map(|i| fp61_add(fp61_add(parts[0].2[i], parts[1].2[i]), parts[2].2[i])).collect();
        let val: Vec<f32> = field.iter().map(|&v| decode(v, frac) as f32).collect();
        if tag == "y" {
            y_field = field;
            y_f32 = val.clone();
        }
        if let Some(rv) = ref_stage(r, &tag) {
            let c = cosine(&val, &rv);
            let me = val.iter().zip(&rv).fold(0f64, |m, (&a, &b)| m.max((a as f64 - b as f64).abs()));
            println!("  [{mode}] stage {tag:>9}: cos {c:.6}  max|err| {me:.3e}");
            if tag == "y" {
                cos_y = c;
                max_err = me;
            }
            stage_cos.push((tag, c));
        }
    }
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            return Err(format!("child exited with {st}"));
        }
    }
    let wall_ms = t_wall.elapsed().as_secs_f64() * 1e3;
    let miner = if mode == "b" { std::fs::read_to_string(dir.join("miner_stats.json")).ok() } else { None };
    for f in ["client.sock", "peer0.sock", "peer1.sock", "peer2.sock", "miner.sock", "miner_stats.json"] {
        let _ = std::fs::remove_file(dir.join(f));
    }
    let _ = std::fs::remove_dir(&dir);
    let checked = !cfg.weaken.as_deref().unwrap_or("").split(',').any(|w| w == "mac");
    if checked && client_mac_ok != Some(true) {
        return Err(format!("CLIENT_MAC_REJECT ({client_mac_ok:?})"));
    }
    Ok(ModeResult { mode: mode.into(), wall_ms, online_wall_ms, cos_y, max_abs_err_y: max_err, y: y_f32, client_mac_ok, stage_cos, custodians: stats, miner })
}

fn max_abs_diff(a: &[f32], b: &[f32]) -> f64 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(0f64, |m, (&x, &y)| m.max((x as f64 - y as f64).abs()))
}

/// Malicious-custodian suite: every deviation class as a real 3-process run, once against the real checks and
/// once with the check that targets it disabled. A class passes ("tooth") when the real run aborts and the
/// weakened run, in which the same deviation demonstrably fired, completes. The output effect of the deviation
/// (`max |dy|` against an honest run, next to honest run-to-run noise) is reported, not required: an error at a
/// `2^48`-scaled intermediate can land below the output's rounding noise, and `mac_corr` corrupts a MAC only. The `gap_*` classes deviate inside a nonlinear
/// gate, which the MAC layer does not cover; they are expected to be accepted and are reported as open.
fn suite_main(args: &[String], threads: usize, x0: &[f32], r: &RefOut, t: usize) -> Result<(), String> {
    let json_path = arg(args, "--json").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_3proc_malicious_suite.json"));
    let honest = |label: &str| -> Result<ModeResult, String> {
        let h = run_mode("a", threads, false, x0, t, r, 10, &RunCfg::default())?;
        println!("suite: honest {label}: wall {:.0} ms, cos {:.6}", h.wall_ms, h.cos_y);
        Ok(h)
    };
    let (h1, h2) = (honest("1")?, honest("2")?);
    let noise = max_abs_diff(&h1.y, &h2.y);
    println!("suite: honest run-to-run max|dy| = {noise:.3e}");
    // (class, deviating custodian, check disabled in the weakened run, what the deviation is)
    let caught: [(&str, usize, &str, &str); 17] = [
        ("input_auth", 1, "mac", "wrong masked share in the authentication of the client input"),
        ("linear", 1, "mac", "error added to the custodian's own share of qkv after the local projection"),
        ("square_out", 1, "mac", "error added to the custodian's output share of a Beaver square"),
        ("mul_open", 1, "mac", "wrong share of e = x - alpha in a Beaver product opening"),
        ("mul_out", 1, "mac", "error added to the custodian's output share of a Beaver product"),
        ("mul_triple", 1, "sacrifice", "dealer deals gamma = alpha beta + delta with a MAC consistent with the bad gamma"),
        ("mac_corr", 1, "mac", "dealer deals a wrong MAC correction for alpha"),
        ("to_pair", 0, "mac", "dealer hands a wrong share to the pair before the Gram/QK matmuls"),
        ("matmul_open", 1, "mac", "wrong share of E = X - A in the matrix Beaver opening"),
        ("gdn_open", 1, "mac", "wrong share of F_t = delta_t - B_t in the forward substitution"),
        ("trunc_open", 1, "mac", "wrong share of z = x + u in a field-linear truncation"),
        ("trunc_dealer", 1, "dual", "truncation dealer deals wrong floor parts with consistent MACs"),
        ("pc_open", 1, "mac", "wrong share of e = x - alpha in a polynomial (carry or range) check"),
        ("spline_open", 1, "mac", "wrong share of z = t + u in a spline opening"),
        ("spline_dealer", 1, "dual", "spline dealer puts the DPF point a quarter of the buckets off its mask"),
        ("spline_eval", 1, "mac", "evaluator adds an error to its spline output share"),
        ("output", 1, "mac", "wrong output share sent to the client"),
    ];
    // Not a custodian deviation: an honest but out-of-calibration client input (x0 scaled by 16), which the
    // truncation range checks reject and unchecked arithmetic would silently wrap.
    let (input_row, input_ok) = {
        let strong = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { input_scale: 16.0, ..Default::default() });
        // Both the truncation range checks and the spline window (discrepancy) checks reject it on their own.
        let only = |w: &str| run_mode("a", threads, false, x0, t, r, 10, &RunCfg { input_scale: 16.0, weaken: Some(w.into()), ..Default::default() }).is_err();
        let (range_alone, window_alone) = (only("dual"), only("range"));
        let weak = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { input_scale: 16.0, weaken: Some("range,dual".into()), ..Default::default() });
        let rejected = strong.is_err();
        let weak_ok = weak.is_ok();
        let weak_cos = weak.as_ref().map(|w| w.cos_y).unwrap_or(f64::NAN);
        println!("suite:  input_scale: real checker {}, range checks alone reject {range_alone}, spline window checks alone reject {window_alone}, weakened (-range,dual) {} (cos {weak_cos:.4})", if rejected { "REJECTS" } else { "ACCEPTS" }, if weak_ok { "accepts" } else { "rejects" });
        let row = format!(
            "{{\"class\":\"input_scale_16\",\"deviation\":\"client input scaled by 16, outside the calibrated ranges\",\"real_checker\":\"{}\",\"real_outcome\":{:?},\"rejected_with_only_range_checks\":{range_alone},\"rejected_with_only_spline_window_checks\":{window_alone},\"weakened_check_disabled\":\"range,dual\",\"weakened_accepts\":{weak_ok},\"weakened_cos_y\":{weak_cos:.4},\"tooth\":{}}}",
            if rejected { "rejects" } else { "accepts" },
            strong.as_ref().err().cloned().unwrap_or_else(|| "ACCEPTED".into()),
            rejected && weak_ok
        );
        (row, rejected && weak_ok && range_alone && window_alone)
    };
    let fired = |m: &ModeResult| m.custodians.iter().any(|c| c.contains("\"tamper_fired\":true"));
    let mut rows = Vec::new();
    let mut all_ok = true;
    for (class, pref, weaken, what) in caught {
        // The dealer role of a call is `call mod 3`, so a given step class may never put a given custodian in the
        // deviating role; take the first custodian (preferred one first) whose weakened run shows the deviation fired.
        let mut who = pref;
        let mut weak = Err(String::new());
        for cand in [pref, (pref + 1) % 3, (pref + 2) % 3] {
            who = cand;
            weak = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), cand)), weaken: Some(weaken.into()), ..Default::default() });
            if matches!(&weak, Ok(w) if fired(w)) {
                break;
            }
        }
        let strong = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), ..Default::default() });
        let rejected = strong.is_err();
        let (weak_ok, weak_fired, diff) = match &weak {
            Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y)),
            Err(_) => (false, false, f64::NAN),
        };
        let tooth = rejected && weak_ok && weak_fired;
        all_ok &= tooth;
        let why = match &strong {
            Err(e) => e.clone(),
            Ok(_) => "ACCEPTED".into(),
        };
        println!("suite: {class:>12} (custodian {who}): real checker {}, weakened (-{weaken}) {}, max|dy| {diff:.3e} -> {}", if rejected { "REJECTS" } else { "ACCEPTS" }, if weak_ok { "accepts" } else { "rejects" }, if tooth { "tooth" } else { "FAIL" });
        rows.push(format!(
            "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker\":\"{}\",\"real_outcome\":{:?},\"weakened_check_disabled\":\"{weaken}\",\"weakened_accepts\":{weak_ok},\"weakened_tamper_fired\":{weak_fired},\"weakened_max_abs_dy\":{},\"weakened_dy_above_honest_noise\":{},\"tooth\":{tooth}}}",
            if rejected { "rejects" } else { "accepts" },
            why,
            if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() },
            diff > noise,
        ));
    }
    // Dealer-free mode: the helper of the distributed spline-key generation cheats.
    if SUITE_DEALER_FREE.load(std::sync::atomic::Ordering::Relaxed) {
        let helper: [(&str, &str, &str); 3] = [
            ("dkg_product", "sacrifice,dual", "helper sends one wrong mask-bit product share"),
            ("dkg_ole", "sacrifice,dual", "helper sends one wrong payload-OLE share"),
            ("dkg_pad", "dual", "helper sends one wrong OT pad (keys no longer one-hot)"),
        ];
        for (class, weaken, what) in helper {
            let mut who = 0;
            let mut weak = Err(String::new());
            for cand in 0..3 {
                who = cand;
                weak = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), cand)), weaken: Some(weaken.into()), ..Default::default() });
                if matches!(&weak, Ok(w) if fired(w)) {
                    break;
                }
            }
            let strong = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), ..Default::default() });
            let single: Vec<(String, bool)> = weaken.split(',').map(|w| (w.to_string(), run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), weaken: Some(w.into()), ..Default::default() }).is_err())).collect();
            let rejected = strong.is_err();
            let (weak_ok, weak_fired, diff) = match &weak {
                Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y)),
                Err(_) => (false, false, f64::NAN),
            };
            let tooth = rejected && weak_ok && weak_fired;
            all_ok &= tooth;
            println!("suite: helper {class:>11} (custodian {who}): real checker {}, weakened (-{weaken}) {}, single-check rejections {single:?}, max|dy| {diff:.3e} -> {}", if rejected { "REJECTS" } else { "ACCEPTS" }, if weak_ok { "accepts" } else { "rejects" }, if tooth { "tooth" } else { "FAIL" });
            rows.push(format!(
                "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker\":\"{}\",\"weakened_check_disabled\":\"{weaken}\",\"weakened_accepts\":{weak_ok},\"weakened_tamper_fired\":{weak_fired},\"rejected_with_single_check_disabled\":{{{}}},\"weakened_max_abs_dy\":{},\"tooth\":{tooth}}}",
                if rejected { "rejects" } else { "accepts" },
                single.iter().map(|(w, rj)| format!("\"{w}\":{rj}")).collect::<Vec<_>>().join(","),
                if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() },
            ));
        }
    }
    let mut gap_rows = Vec::new();
    // Mode B: conversion to Z_Q5, body shares and decryption shares are not authenticated (open); a deviation that
    // keeps the decrypted product inside its message window is accepted.
    let gaps: [(&str, usize, &str); 2] = [
        ("modeb_body", 1, "Mode B: custodian adds 2^20 to one entry of its LWE body share"),
        ("modeb_dec", 1, "Mode B: custodian adds 16 Delta to one entry of its decryption share"),
    ];
    for (class, who, what) in gaps {
        let strong = run_mode("b", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), ..Default::default() });
        let (acc, f, diff) = match &strong {
            Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y)),
            Err(_) => (false, false, f64::NAN),
        };
        println!("suite: gap {class:>12}: real checker {} (fired {f}), max|dy| {diff:.3e} -> open", if acc { "ACCEPTS" } else { "rejects" });
        gap_rows.push(format!(
            "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker_accepts\":{acc},\"tamper_fired\":{f},\"max_abs_dy\":{}}}",
            if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() }
        ));
    }
    let json = format!(
        "{{\n\"benchmark\":\"bonsai27b_3proc_malicious_suite\",\n\"dealer_free\":{},\n\"tokens\":{t},\n\"threads_per_process\":{threads},\n\"tamper_delta\":{},\n\"honest\":{{\"wall_ms\":[{:.1},{:.1}],\"cos_y\":[{:.7},{:.7}],\"run_to_run_max_abs_dy\":{noise:.4e}}},\n\"caught\":[\n{}\n],\n\"range_input\":{input_row},\n\"open_gaps\":[\n{}\n],\n\"all_teeth\":{all_ok}\n}}\n",
        SUITE_DEALER_FREE.load(std::sync::atomic::Ordering::Relaxed),
        mpc::TAMPER_DELTA,
        h1.wall_ms,
        h2.wall_ms,
        h1.cos_y,
        h2.cos_y,
        rows.join(",\n"),
        gap_rows.join(",\n"),
    );
    std::fs::write(&json_path, json).map_err(|e| e.to_string())?;
    println!("wrote {}", json_path.display());
    if all_ok && input_ok { Ok(()) } else { Err("malicious-custodian suite: a class lacks its tooth".into()) }
}

fn client_main(args: &[String]) -> Result<(), String> {
    let modes: Vec<&str> = match arg(args, "--mode").as_deref() {
        Some("a") => vec!["a"],
        Some("b") => vec!["b"],
        _ => vec!["a", "b"],
    };
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(3);
    let trace = args.iter().any(|a| a == "--trace");
    let dealer_free = args.iter().any(|a| a == "--dealer-free");
    let json_path = arg(args, "--json").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_full_layer0_3proc.json"));
    let dir = model_dir();
    dark_pouw::par::set_num_threads(threads.max(4));
    let tl = Instant::now();
    let m = Layer0::load(&dir)?;
    let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;
    let ids = tok.encode_with_specials(&chat_render(None, PROMPT))?;
    let t: usize = arg(args, "--t").map(|s| s.parse().unwrap()).unwrap_or(ids.len()).min(ids.len());
    let ids = &ids[..t];
    let x0 = embed_rows(&dir, ids)?;
    let tr = Instant::now();
    let r = reference_forward(&m, &x0, t);
    let ref_ms = tr.elapsed().as_secs_f64() * 1e3;
    println!("client: {t} tokens, model load {:.0} ms, f64 reference {ref_ms:.0} ms", tl.elapsed().as_secs_f64() * 1e3 - ref_ms);
    if args.iter().any(|a| a == "--suite") {
        if args.iter().any(|a| a == "--dealer-free") {
            SUITE_DEALER_FREE.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        drop(m);
        return suite_main(args, threads, &x0, &r, t);
    }
    // Public calibration on a different text: rsqrt site bounds and the Mode B integer scale.
    let cids = tok.encode_with_specials(&chat_render(None, CALIB))?;
    let rc = reference_forward(&m, &embed_rows(&dir, &cids)?, cids.len());
    let ms_rows = |v: &[f32], w: usize| -> (f64, f64) {
        let s: Vec<f64> = v.chunks_exact(w).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>()).collect();
        (s.iter().cloned().fold(f64::MAX, f64::min), s.iter().cloned().fold(0.0, f64::max))
    };
    let checks = [("rs_in (ss x0)", ms_rows(&rc.x0, D), 4.0 - 4.0 / 64.0), ("rs_post (ss h1)", ms_rows(&rc.h1, D), 2048.0 - 32.0), ("rs_g (ss core)", ms_rows(&rc.core, HD), 128.0 - 2.0)];
    for (name, (lo, hi), lim) in checks {
        println!("calibration {name}: [{lo:.3e}, {hi:.3e}] (table top {lim})");
        if hi >= lim {
            return Err(format!("calibration bound exceeded for {name}"));
        }
    }
    let wout = IntWeight::from_ternary("out_proj", &m.out.codes, &m.out.scales, m.out.rows, m.out.cols, modeb::LQ);
    let plan_b = Dec5Plan::for_weight(&wout, 2 * t * D);
    let mut gr = rc.gated.clone();
    for row in gr.chunks_exact_mut(VAL_DIM) {
        signed_fwht_f32(row, &m.out.signs, HADAMARD_BLOCK);
    }
    let l2max = gr.chunks_exact(VAL_DIM).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>().sqrt()).fold(0.0, f64::max);
    let fb = ((plan_b.x_l2_max / (2.0 * l2max)).log2().floor() as i64).clamp(4, 24) as u32;
    println!("mode B: Delta = 2^{}, x_l2_max {:.1}, calibration max row L2 {l2max:.3} -> high limb 2^{fb}, low limb +{} bits, failure bound 2^{:.1}", plan_b.jr.delta_bits, plan_b.x_l2_max, modeb::LIMB_BITS, plan_b.fail_log2);
    drop(m);

    let mut results = Vec::new();
    for mode in modes {
        println!("== mode {mode}: spawning {} processes", if mode == "b" { 4 } else { 3 });
        // `--deviate CLASS:CUSTODIAN[:WEAKEN]` runs one malicious-custodian configuration instead of the honest one.
        let cfg = match arg(args, "--deviate") {
            None => RunCfg { dealer_free, input_scale: arg(args, "--input-scale").map(|v| v.parse().unwrap()).unwrap_or(0.0), weaken: arg(args, "--weaken"), ..Default::default() },
            Some(sp) => {
                let f: Vec<&str> = sp.split(':').collect();
                RunCfg { tamper: Some((f[0].into(), f[1].parse().map_err(|_| "bad --deviate")?)), weaken: f.get(2).map(|w| w.to_string()), ..Default::default() }
            }
        };
        let res = run_mode(mode, threads, trace, &x0, t, &r, fb, &cfg)?;
        println!("== mode {mode}: wall {:.0} ms, cos(y, ref) = {:.6}, max|err| = {:.3e}", res.wall_ms, res.cos_y, res.max_abs_err_y);
        results.push(res);
    }
    // Malicious dealer: custodian 0 blends one key of its first dealt spline call (unit sum kept). The evaluators
    // must abort on the one-hot check.
    let tamper = run_mode("a", threads, false, &x0, t.min(4), &r, fb, &RunCfg { tamper_onehot: true, ..Default::default() }); // causal: the first 4 reference rows are the 4-token reference
    let tamper_rejected = matches!(&tamper, Err(e) if e.starts_with("CUSTODIAN_ABORT"));
    println!("== malicious-dealer one-hot test: {}", match &tamper { Err(e) => format!("rejected ({e})"), Ok(_) => "ACCEPTED (check failed to fire)".into() });
    let modes_json: Vec<String> = results
        .iter()
        .map(|res| {
            format!(
                "{{\"mode\":\"{}\",\"client_output_mac_ok\":{},\"description\":\"{}\",\"wall_ms\":{:.1},\"online_wall_ms\":{:.1},\"cos_y_vs_f64_reference\":{:.7},\"max_abs_err_y\":{:.4e},\"stage_cosine\":{{{}}},\"custodians\":[{}]{}}}",
                res.mode,
                res.client_mac_ok.map(|b| b.to_string()).unwrap_or("null".into()),
                if res.mode == "a" { "every projection local on each share (8 u8 x s8 byte-limb planes, 0 B); products and nonlinearities in dealer-assisted 3PC with one-round vector-payload AES-DPF splines and the one-hot check" } else { "as mode a, with out_proj outsourced to a miner OS process as a Q5 Matrix-LWE Dark-PoUW job (encrypt per custodian, mine + settle, joint decryption over sockets)" },
                res.wall_ms,
                res.online_wall_ms,
                res.cos_y,
                res.max_abs_err_y,
                res.stage_cos.iter().map(|(k, c)| format!("\"{k}\":{c:.7}")).collect::<Vec<_>>().join(","),
                res.custodians.join(","),
                res.miner.as_ref().map(|m| format!(",\"miner\":{m}")).unwrap_or_default(),
            )
        })
        .collect();
    let mut tag_counts = BTreeMap::new();
    for &i in ids {
        *tag_counts.entry(i).or_insert(0usize) += 1;
    }
    let json = format!(
        "{{\n\"benchmark\":\"bonsai27b_full_layer0_3proc\",\n\"model\":\"Ternary-Bonsai-2.5-27B layer 0 (Gated-DeltaNet + SwiGLU), real weights\",\n\"prompt\":{:?},\n\"tokens\":{t},\n\"distinct_tokens\":{},\n\"processes\":\"client + 3 custodian OS processes (self-exec) over UnixStream; mode b adds a miner process\",\n\"threads_per_process\":{threads},\n\"trace_openings_to_client\":{trace},\n\"reference\":\"f64 forward of the same weights (transformers Qwen3_5GatedDeltaNet semantics, recurrent gated delta rule)\",\n\"reference_ms\":{ref_ms:.1},\n\"spline_correlations\":\"{}\",\n\"malicious_dealer_onehot_test\":{{\"tokens\":{},\"blended_key\":\"(1-delta) e_alpha + delta e_alpha+1, unit sum preserved\",\"rejected_by_custodians\":{tamper_rejected}}},\n\"modes\":[\n{}\n]\n}}\n",
        PROMPT,
        tag_counts.len(),
        if dealer_free { "dealer-free (dark_nonlin::dpf_dkg3; the call's dealer is the helper and deals only the one-hot check tuples)" } else { "rotating dealer" },
        t.min(4),
        modes_json.join(",\n"),
    );
    std::fs::write(&json_path, json).map_err(|e| e.to_string())?;
    println!("wrote {}", json_path.display());
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let res = if args.iter().any(|a| a == "--custodian") {
        custodian_main(&args)
    } else if args.iter().any(|a| a == "--miner") {
        let dir = PathBuf::from(arg(&args, "--dir").unwrap());
        let threads = arg(&args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(3);
        modeb::miner_main(&dir, &model_dir(), threads)
    } else {
        client_main(&args)
    };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
    let _ = (P61, Path::new("."));
}

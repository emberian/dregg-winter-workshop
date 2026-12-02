//! `--full-model`: the whole model's generation loop on three custodian processes and the client
//! ([`super::model_rns`]). The client sends, per step, its masked embedding rows (prefill: the prompt's tokens, then
//! one token per decode step) and receives only the greedy token's index with its MACs in both planes; it checks the
//! MACs and the two planes, looks up the token's embedding row itself and sends it as the next step's input.

use super::argmax::CmpTables;
use super::layer::{self, IntProj, Plan};
use super::layer_rns::{MlpR, NormSite, PlanR, ProjR, Sites};
use super::model::*;
use super::model_rns::{step, traffic, HeadR, LayerR, ModelR, ModelState};
use super::mpc::ring::linear::Codes;
use super::mpc::ring::{Arith, Aw, ZmExt2};
use super::mpc::Party;
use super::net::*;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use std::path::Path;
use std::time::Instant;

/// Vocabulary size of the LM head.
pub const VOCAB: usize = 248320;

fn proj_of(p: PackedTernary) -> ProjR {
    let q = p.scales.iter().map(|&s| (s as f64 * (1u64 << layer::FQ) as f64).round() as i128).collect();
    ProjR { n: p.rows, k: p.cols, codes: Codes::Packed(p.words), q, signs: p.signs }
}

fn mlp_of(m: Mlp<PackedTernary>) -> MlpR {
    let ints = |v: &[u64]| -> Vec<i128> { v.iter().map(|&x| super::mpc::fp_signed(x)).collect() };
    let ln_post: Vec<u64> = m.ln_post.iter().map(|&w| super::mpc::fp_from_i128((w as f64 * (D as f64).sqrt() * (1u64 << layer::FNW) as f64).round() as i128)).collect();
    MlpR {
        ln_post: ints(&ln_post),
        gate: proj_of(m.gate),
        up: proj_of(m.up),
        down: proj_of(m.down),
        rs_post: layer::rs_post_site(),
        silu16: layer::silu16_table(),
        norm_post: NormSite { pre: 4, vb_x: 30, vb_out: 55 },
        gate_vb: layer::FN + layer::FROT + layer::FQ + 4,
        gate_out: 5,
        vb_up: 37 + 5,
        vb_act: 49,
        vb_down: 47,
    }
}

/// The first `nlayers` decoder layers, the final norm and the LM head from the pack's `model.safetensors`, codes packed
/// (two bits per weight) in memory.
pub fn load_model(dir: &Path, nlayers: usize, cal: Option<&super::model_full::Calib>, attn: &mut dyn FnMut(&SafetensorsShard, usize, Option<&super::model_full::LayerCalib>) -> Result<Box<dyn super::model_rns::AttnMixer>, String>) -> Result<(ModelR, Vec<Box<dyn super::model_rns::AttnMixer>>), String> {
    let sh = SafetensorsShard::open(&dir.join("model.safetensors"))?;
    let mut layers = Vec::with_capacity(nlayers);
    let mut mixers = Vec::new();
    let gmax = |w: &[f32]| w.iter().fold(0f64, |m, &v| m.max((v as f64).abs()));
    let lcal = |i: usize| -> Result<Option<&super::model_full::LayerCalib>, String> {
        match cal {
            None => Ok(None),
            Some(c) => c.layers.iter().find(|l| l.layer == i).map(Some).ok_or(format!("the calibration has no layer {i}")),
        }
    };
    for i in 0..nlayers {
        let lc = lcal(i)?;
        if is_full_attention(i) {
            let m = Mlp::<PackedTernary>::load_as(&sh, i)?;
            let gp = gmax(&m.ln_post);
            let mut mlp = mlp_of(m);
            if let Some(lc) = lc {
                apply_mlp_sites(&mut mlp, &layer_sites(lc, 0.0, gp));
            }
            mixers.push(attn(&sh, i, lc)?);
            layers.push(LayerR::Attn { mlp, slot: mixers.len() - 1 });
        } else {
            let m = Layer0::<PackedTernary>::load_layer_as(&sh, i)?;
            let mut plan = Plan::from_layer(&m, |p: &PackedTernary| IntProj { codes: Vec::new(), q: Vec::new(), signs: p.signs.clone(), n: p.rows, k: p.cols });
            let (gi, gp) = (gmax(&m.ln_in), gmax(&m.ln_post));
            let ls = lc.map(|lc| layer_sites(lc, gi, gp));
            let mut sites = Sites::layer0();
            if let Some(ls) = &ls {
                apply_gdn_sites(&mut plan, &mut sites, ls, &m.a_log, &m.dt_bias);
            }
            let Layer0 { qkv, z, out, gate, up, down, ln_post, .. } = m;
            let mut mlp = mlp_of(Mlp { ln_post, gate, up, down });
            if let Some(ls) = &ls {
                apply_mlp_sites(&mut mlp, ls);
            }
            let pr = PlanR::from_parts(&plan, proj_of(qkv), proj_of(z), proj_of(out), mlp, sites);
            layers.push(LayerR::Gdn { plan, pr });
        }
    }
    let norm: Vec<f32> = f32s(&sh.read_raw("language_model.model.norm.weight")?);
    if norm.len() != D {
        return Err(format!("final norm: {} weights", norm.len()));
    }
    let norm_w = norm.iter().map(|&w| (w as f64 * (D as f64).sqrt() * (1u64 << layer::FNW) as f64).round() as i128).collect();
    let lm = proj_of(PackedTernary::load_named(&sh, "language_model.lm_head", VOCAB, D)?);
    // The final norm's site from the rows entering it, and the comparison scale 2^LS from the last position's logits:
    // every pairwise difference below 2^18 at that scale (inside greater's 2^19 - 2^9) for logits below 2^(18 - LS - 1).
    let (rs, site, lmax) = match cal {
        Some(c) => {
            let ss = c.fin.get("final_ss").map(|r| r.hi).ok_or("calibration: no final_ss")?;
            let lmax = c.fin.get("logits_last").map(|r| r.abs()).ok_or("calibration: no logits_last")?;
            let (rs, site) = norm_site(ss, gmax(&norm), 2);
            (rs, site, lmax)
        }
        None => (layer::rs_post_site(), NormSite { pre: 4, vb_x: 30, vb_out: 55 }, 64.0),
    };
    let lb = clog2(2.0 * lmax).max(1) as u32;
    let ls = 18 - lb - 1;
    let head = HeadR { rs, site, norm_w, lm, logit_shift: 37 - ls, logit_vb: 37 + lb };
    Ok((ModelR { layers, head }, mixers))
}

/// The attention mixer's calibration windows from the layer's calibrated sites (each widened by 2, as
/// [`super::attn_rns::AttnCalib::default`] is).
fn attn_calib(lc: &super::model_full::LayerCalib) -> super::attn_rns::AttnCalib {
    let r = |n: &str| lc.sites.get(n);
    let mut c = super::attn_rns::AttnCalib::default();
    if let Some(x) = r("x_ss") {
        c.x_ss = (x.lo / 2.0, x.hi * 2.0);
    }
    if let (Some(q), Some(k)) = (r("q_ss"), r("k_ss")) {
        c.qk_ss = (q.lo.min(k.lo) / 2.0, q.hi.max(k.hi) * 2.0);
    }
    if let Some(g) = r("q_gate") {
        c.gate = 2.0 * g.abs();
    }
    c
}

/// Custodian side of `--full-model`; `calib`: the per-layer calibration (`model_full::Calib` JSON).
pub fn full_custodian(mut p: Party, dir: &Path, nlayers: usize, calib: Option<&Path>, layer_arg: Option<usize>) -> Result<(), String> {
    let t_load = Instant::now();
    let cal = match calib {
        Some(f) => Some(super::model_full::Calib::from_json(&std::fs::read_to_string(f).map_err(|e| format!("calibration {}: {e}", f.display()))?)?),
        None => None,
    };
    let mut attn_loader = |sh: &SafetensorsShard, i: usize, lc: Option<&super::model_full::LayerCalib>| -> Result<Box<dyn super::model_rns::AttnMixer>, String> {
        let c = lc.map(attn_calib).unwrap_or_default();
        Ok(Box::new(AttnRns { w: super::attn_rns::AttnLayer::load_with(sh, i, super::attn_rns::DEFAULT_MAX_CTX, c)?, cache: super::attn_rns::KvCache2::new() }))
    };
    let (model, attn) = load_model(dir, nlayers, cal.as_ref(), &mut attn_loader)?;
    let load_ms = t_load.elapsed().as_secs_f64() * 1e3;
    let tabs = CmpTables::new();
    let tamper_layer = match (layer_arg, p.tamper.take()) {
        (Some(l), Some(c)) => Some((l, c)),
        (None, c) => {
            p.tamper = c;
            None
        }
        (Some(_), None) => return Err("--tamper-layer without --tamper".into()),
    };
    let mut st = ModelState { gdn: Vec::new(), attn, tokens: 0, tamper_layer, debug: std::env::args().any(|a| a == "--debug-open") };
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    let mut steps = Vec::new();
    for k in 0u64.. {
        let hdr = p.net.client.recv().map_err(|e| e.to_string())?;
        if hdr == b"DONE" {
            break;
        }
        let t = u64::from_le_bytes(hdr[..8].try_into().map_err(|_| "bad step header")?) as usize;
        let (t0, (on0, off0, r0)) = (Instant::now(), traffic(&p));
        // masked input: pair-seeded RHOS (0 custodian rounds, never reveals Delta), public x0 - rho back
        p.net.set_stage("input_auth");
        let x0 = p.recv_masked_input_r::<ZmExt2>(t * D, &format!("full/{k}"))?;
        let idx = step(&mut p, &model, &mut st, &tabs, &x0);
        p.flush();
        let ms = t0.elapsed().as_secs_f64() * 1e3;
        let mut iv = idx.v.clone();
        if p.fire("output") {
            iv[0] = ZmExt2::add(iv[0], ZmExt2::from_i128(1));
        }
        p.open_to_client_r::<ZmExt2>("y", 0, &iv);
        p.send_output_macs_r::<ZmExt2>(&idx);
        let (on1, off1, r1) = traffic(&p);
        steps.push(format!("{{\"tokens\":{t},\"ms\":{ms:.1},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{}}}", on1 - on0, off1 - off0, r1 - r0));
    }
    let stages: Vec<String> = p.net.stats.iter().map(|(k, s)| format!("\"{k}\":{{\"online_sent\":{},\"offline_sent\":{},\"rounds\":{}}}", s.online_sent, s.offline_sent, s.rounds)).collect();
    let json = format!(
        "{{\"id\":{},\"layers\":{nlayers},\"load_ms\":{load_ms:.1},\"rns_truncated_elements\":{},\"rns_stat_dist_bound\":{:e},\"mac_checked_openings\":{},\"tamper\":{:?},\"tamper_fired\":{},\"steps\":[{}],\"stages\":{{{}}}}}",
        p.id,
        p.rns_truncated,
        p.rns_stat_dist,
        p.mac_checked,
        p.tamper.clone().unwrap_or_default(),
        p.tamper_fired(),
        steps.join(","),
        stages.join(",")
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

/// One step's outcome at the client.
pub struct ClientStep {
    pub token: Option<u32>,
    pub mac_ok: bool,
    pub debug: Vec<(String, Vec<f32>)>,
}

/// Client side of one step: the masked input of `x` (`t x D` embeddings), then the token and its MACs.
pub fn client_step(links: &mut [Link], x: &[f32]) -> Result<ClientStep, String> {
    let t = x.len() / D;
    for l in links.iter_mut() {
        l.send(&(t as u64).to_le_bytes()).map_err(|e| e.to_string())?;
    }
    let xi: Vec<i128> = x.iter().map(|&v| (v as f64 * (1u64 << layer::FX) as f64).round() as i128).collect();
    let mut zc = super::client_two_plane_input(links, &xi)?;
    let recv3 = |links: &mut [Link]| -> Result<Vec<Vec<u8>>, String> { links.iter_mut().map(|l| l.recv().map_err(|e| format!("CUSTODIAN_ABORT: {e}"))).collect() };
    let mut debug = Vec::new();
    let (tag, val) = loop {
        let msgs = recv3(links)?;
        let (tag, _, val) = zc.open(&msgs);
        if tag == "y" {
            break (tag, val);
        }
        debug.push((tag, val));
    };
    if tag != "y" || val.len() != 1 {
        return Err(format!("expected the token opening, got {tag} with {} values", val.len()));
    }
    let macs = recv3(links)?;
    let mac_ok = macs.iter().all(|m| m.starts_with(b"MAC2")) && zc.check_macs(&macs) && zc.plane_reject.is_none();
    let v = val[0] as f64;
    let token = if v >= 0.0 && v < VOCAB as f64 && v.fract() == 0.0 { Some(v as u32) } else { None };
    Ok(ClientStep { token, mac_ok, debug })
}

#[allow(dead_code)]
fn _types(_: Aw<ZmExt2>) {}

/// The outcome of one generation run at the client.
pub struct GenRun {
    pub tokens: Vec<u32>,
    pub mac_ok: Vec<bool>,
    pub step_ms: Vec<f64>,
    pub custodians: Vec<String>,
    pub wall_ms: f64,
    /// `--debug-open`: the first step's diagnostic openings `(tag, values)`.
    pub debug: Vec<(String, Vec<f32>)>,
}

/// Spawn three custodians with `--full-model`, run a prefill of `prompt` (its embedding rows) and `n_new - 1` decode
/// steps, and collect the tokens. `tamper`: `(class, custodian)` (`3`: all); `weaken`: checks off at every custodian.
pub fn generate(dir: &Path, threads: usize, nlayers: usize, calib: Option<&Path>, prompt: &[u32], n_new: usize, tamper: Option<(&str, usize, Option<usize>)>, weaken: Option<&str>) -> Result<GenRun, String> {
    use std::os::unix::net::UnixListener;
    use std::process::Command;
    let rd = std::env::temp_dir().join(format!("b3pfull-{}-{}", std::process::id(), super::urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&rd).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(rd.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let t_wall = Instant::now();
    let mut children = Vec::new();
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&rd).args(["--mode", "a", "--full-model", "--threads", &threads.to_string(), "--layers", &nlayers.to_string()]);
        if std::env::args().any(|a| a == "--debug-open") {
            c.arg("--debug-open");
        }
        if let Some((class, who, layer)) = tamper {
            if who == i || who == 3 {
                c.args(["--tamper", class]);
                if let Some(l) = layer {
                    c.args(["--tamper-layer", &l.to_string()]);
                }
            }
        }
        if let Some(f) = calib {
            c.arg("--calib").arg(f);
        }
        if let Some(w) = weaken {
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
    let abort = |children: &mut Vec<std::process::Child>, e: String| -> String {
        let mut codes = Vec::new();
        for c in children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            codes.push(c.wait().map(|s| s.code()).unwrap_or(None));
        }
        format!("{e} (custodian exit codes {codes:?})")
    };
    for l in links.iter_mut() {
        match l.recv() {
            Ok(r) if r == b"READY" => {}
            Ok(_) => return Err(abort(&mut children, "custodian sent something other than READY".into())),
            Err(e) => return Err(abort(&mut children, format!("CUSTODIAN_ABORT before READY: {e}"))),
        }
    }
    let (mut tokens, mut mac_ok, mut step_ms) = (Vec::new(), Vec::new(), Vec::new());
    let mut debug = Vec::new();
    let mut x = embed_rows(dir, prompt)?;
    for _ in 0..n_new {
        let t0 = Instant::now();
        let s = match client_step(&mut links, &x) {
            Ok(s) => s,
            Err(e) => return Err(abort(&mut children, e)),
        };
        step_ms.push(t0.elapsed().as_secs_f64() * 1e3);
        mac_ok.push(s.mac_ok);
        if debug.is_empty() {
            debug = s.debug;
        }
        let Some(tok) = s.token else { return Err(abort(&mut children, "CLIENT_REJECT: the opened token is not a vocabulary index".into())) };
        if !s.mac_ok && !weaken.unwrap_or("").split(',').any(|w| w == "mac") {
            return Err(abort(&mut children, format!("CLIENT_MAC_REJECT at token {}", tokens.len())));
        }
        tokens.push(tok);
        x = embed_rows(dir, &[tok])?;
    }
    let mut custodians = vec![String::new(); 3];
    for (i, l) in links.iter_mut().enumerate() {
        l.send(b"DONE").map_err(|e| e.to_string())?;
        let m = l.recv().map_err(|e| e.to_string())?;
        custodians[i] = String::from_utf8_lossy(m.strip_prefix(b"STATS").unwrap_or(&m)).to_string();
    }
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            return Err(format!("custodian exited with {st}"));
        }
    }
    let _ = std::fs::remove_dir_all(&rd);
    Ok(GenRun { tokens, mac_ok, step_ms, custodians, wall_ms: t_wall.elapsed().as_secs_f64() * 1e3, debug })
}

/// Client of `--full-model`: `--layers N` (default 64), `--gen K` new tokens (default 8), `--t` prompt tokens (default
/// 48), `--json PATH`; `--deviate CLASS:WHO[:WEAKEN]` runs one deviation instead of the honest run.
pub fn full_client(args: &[String]) -> Result<(), String> {
    let dir = super::model_dir();
    let threads: usize = super::arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(8);
    let nlayers: usize = super::arg(args, "--layers").map(|s| s.parse().unwrap()).unwrap_or(64);
    let n_new: usize = super::arg(args, "--gen").map(|s| s.parse().unwrap()).unwrap_or(8);
    let tp: usize = super::arg(args, "--t").map(|s| s.parse().unwrap()).unwrap_or(48);
    let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;
    let ids = tok.encode_with_specials(&chat_render(None, PROMPT))?;
    if ids.len() < tp {
        return Err(format!("the prompt has {} tokens, fewer than --t {tp}", ids.len()));
    }
    let prompt = &ids[..tp];
    let dev = super::arg(args, "--deviate");
    let (tamper, weaken) = match &dev {
        None => (None, super::arg(args, "--weaken")),
        Some(d) => {
            let f: Vec<&str> = d.split(':').collect();
            let layer = super::arg(args, "--tamper-layer").map(|s| s.parse::<usize>().map_err(|_| "bad --tamper-layer")).transpose()?;
            (Some((f[0], f.get(1).and_then(|w| w.parse().ok()).ok_or("--deviate CLASS:WHO[:WEAKEN]")?, layer)), f.get(2).map(|w| w.to_string()))
        }
    };
    let ref_threads: usize = super::arg(args, "--ref-threads")
        .map(|s| s.parse().unwrap())
        .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get()).unwrap_or(threads));
    println!("full model: {nlayers} layers, prompt {tp} tokens, {n_new} new, custodian_threads={threads}, ref_threads={ref_threads}");
    // The cleartext greedy tokens of the same layers (f64/f32 reference, model_full.rs), with each step's top-2 margin.
    let reference = if args.iter().any(|a| a == "--ref") {
        dark_pouw::par::set_num_threads(ref_threads);
        let t0 = Instant::now();
        let m = super::model_full::FullModel::<PackedTernary>::load_as(&dir, nlayers)?;
        let g = super::model_full::greedy_with(&m, prompt, n_new)?;
        let dec_mean_ms = if g.decode_s.is_empty() { 0.0 } else { g.decode_s.iter().sum::<f64>() * 1e3 / g.decode_s.len() as f64 };
        println!(
            "reference: tokens {:?}, margins {:?}, prefill {:.1} ms ({:.3} s/tok), decode mean {:.1} ms ({:.3} s/tok) (total {:.0} ms)",
            g.ids,
            g.margins,
            g.prefill_s * 1e3,
            g.prefill_s / tp as f64,
            dec_mean_ms,
            dec_mean_ms / 1e3,
            t0.elapsed().as_secs_f64() * 1e3
        );
        Some(g)
    } else {
        None
    };
    // Per-layer sites need the calibration (model_full.rs); without it every layer would use layer 0's windows.
    let calib = match super::arg(args, "--calib") {
        Some(f) => Some(std::path::PathBuf::from(f)),
        None => {
            let f = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_full_model_calibration.json");
            if f.exists() {
                Some(f)
            } else if nlayers <= 1 || args.iter().any(|a| a == "--no-calib") {
                None
            } else {
                return Err(format!("no calibration at {}: pass --calib PATH, or --no-calib to run every layer on layer 0's sites", f.display()));
            }
        }
    };
    println!("calibration: {}", calib.as_ref().map(|f| f.display().to_string()).unwrap_or("none (layer 0 sites)".into()));
    let run = generate(&dir, threads, nlayers, calib.as_deref(), prompt, n_new, tamper, weaken.as_deref())?;
    println!("tokens {:?}; MACs {:?}; step ms {:?}", run.tokens, run.mac_ok, run.step_ms);
    let mut debug_logits_max_err: Option<f64> = None;
    let mut debug_logits_cos: Option<f64> = None;
    let mut debug_logits_argmax: Option<(usize, usize)> = None;
    let mut debug_layer_errs: Vec<String> = Vec::new();
    if !run.debug.is_empty() {
        // Diagnostics: the prefill step's openings against the cleartext forward of the same layers.
        dark_pouw::par::set_num_threads(ref_threads);
        let m = super::model_full::FullModel::<PackedTernary>::load_as(&dir, nlayers)?;
        let x0 = m.embed(prompt)?;
        let mut cache = super::model_full::Cache::new(&m);
        let o = super::model_full::forward_chunk(&m, &mut cache, &x0, tp, tp - 1, true, None);
        let last = |v: &[f32]| v[(tp - 1) * D..tp * D].to_vec();
        for (tag, val) in &run.debug {
            let rf: Option<Vec<f32>> = if let Some(i) = tag.strip_prefix("res").and_then(|s| s.parse::<usize>().ok()) {
                o.residuals.get(i).map(|r| last(r))
            } else if tag == "normed" {
                Some(last(&o.normed))
            } else if tag == "logits" {
                Some(o.logits.clone())
            } else {
                None
            };
            if let Some(rf) = rf {
                let me = val.iter().zip(&rf).fold(0f64, |a, (&x, &y)| a.max((x as f64 - y as f64).abs()));
                let cos = cosine(val, &rf);
                let am = |v: &[f32]| v.iter().enumerate().fold((0usize, f32::MIN), |b, (i, &x)| if x > b.1 { (i, x) } else { b }).0;
                let (am_mpc, am_ref) = (am(val), am(&rf));
                let max_ref = rf.iter().fold(0f32, |a, &x| a.max(x.abs()));
                println!("  debug {tag:>7}: cos {cos:.6} max|err| {me:.3e} max|ref| {max_ref:.3e} argmax mpc {am_mpc} ref {am_ref}");
                if tag == "logits" {
                    debug_logits_max_err = Some(me);
                    debug_logits_cos = Some(cos);
                    debug_logits_argmax = Some((am_mpc, am_ref));
                } else {
                    debug_layer_errs.push(format!("{{\"tag\":{tag:?},\"cos\":{cos:.7},\"max_abs_err\":{me:.6e},\"max_abs_ref\":{max_ref:.6e}}}"));
                }
            }
        }
    }
    let agree = reference.as_ref().map(|g| g.ids.iter().zip(&run.tokens).take_while(|(a, b)| a == b).count());
    let mismatches = reference.as_ref().map(|g| g.ids.iter().zip(&run.tokens).filter(|(a, b)| a != b).count());
    if let (Some(g), Some(a), Some(mm)) = (&reference, agree, mismatches) {
        println!("token agreement with the cleartext reference: {a} of {} (mismatches {mm}, reference {:?})", run.tokens.len(), g.ids);
    }
    let mpc_prefill_ms = run.step_ms.first().copied().unwrap_or(0.0);
    let mpc_prefill_s_per_tok = mpc_prefill_ms / 1e3 / tp as f64;
    let mpc_decode_ms: Vec<f64> = run.step_ms.iter().skip(1).copied().collect();
    let mpc_decode_s_per_tok = if mpc_decode_ms.is_empty() {
        None
    } else {
        Some(mpc_decode_ms.iter().sum::<f64>() / 1e3 / mpc_decode_ms.len() as f64)
    };
    let ref_prefill_ms = reference.as_ref().map(|g| g.prefill_s * 1e3);
    let ref_prefill_s_per_tok = reference.as_ref().map(|g| g.prefill_s / tp as f64);
    let ref_decode_ms: Option<Vec<f64>> = reference.as_ref().map(|g| g.decode_s.iter().map(|&s| s * 1e3).collect());
    let ref_decode_s_per_tok = reference.as_ref().and_then(|g| {
        if g.decode_s.is_empty() { None } else { Some(g.decode_s.iter().sum::<f64>() / g.decode_s.len() as f64) }
    });
    let prefill_ratio = ref_prefill_s_per_tok.filter(|&r| r > 0.0).map(|r| mpc_prefill_s_per_tok / r);
    let decode_ratio = match (mpc_decode_s_per_tok, ref_decode_s_per_tok) {
        (Some(m), Some(r)) if r > 0.0 => Some(m / r),
        _ => None,
    };
    let opt_f = |v: Option<f64>| v.map(|x| format!("{x:.6}")).unwrap_or_else(|| "null".into());
    let json = format!(
        "{{\n\"benchmark\":\"bonsai27b_full_model_3proc\",\n\"mac_ring\":\"zm_ext2\",\n\"layers\":{nlayers},\n\"prompt_tokens\":{tp},\n\"generated_tokens\":{n_new},\n\"prompt_ids\":{:?},\n\"tokens\":{:?},\n\"reference_tokens\":{},\n\"reference_margins\":{},\n\"agreeing_prefix\":{},\n\"token_mismatch_count\":{},\n\"prefill_max_logit_gap\":{},\n\"prefill_logit_cosine\":{},\n\"prefill_argmax_mpc\":{},\n\"prefill_argmax_ref\":{},\n\"client_mac_ok\":{:?},\n\"client_step_ms\":{:?},\n\"mpc_prefill_ms\":{mpc_prefill_ms:.1},\n\"mpc_prefill_s_per_tok\":{mpc_prefill_s_per_tok:.6},\n\"mpc_decode_ms\":{mpc_decode_ms:?},\n\"mpc_decode_s_per_tok_mean\":{},\n\"reference_prefill_ms\":{},\n\"reference_prefill_s_per_tok\":{},\n\"reference_decode_ms\":{},\n\"reference_decode_s_per_tok_mean\":{},\n\"prefill_slowdown_ratio\":{},\n\"decode_slowdown_ratio\":{},\n\"wall_ms\":{:.1},\n\"threads\":{threads},\n\"ref_threads\":{ref_threads},\n\"deviation\":{:?},\n\"debug_layers\":[{}],\n\"custodians\":[{}]\n}}\n",
        prompt,
        run.tokens,
        reference.as_ref().map(|g| format!("{:?}", g.ids)).unwrap_or("null".into()),
        reference.as_ref().map(|g| format!("{:?}", g.margins)).unwrap_or("null".into()),
        agree.map(|a| a.to_string()).unwrap_or("null".into()),
        mismatches.map(|m| m.to_string()).unwrap_or("null".into()),
        debug_logits_max_err.map(|e| format!("{e:.6e}")).unwrap_or("null".into()),
        debug_logits_cos.map(|c| format!("{c:.7}")).unwrap_or("null".into()),
        debug_logits_argmax.map(|(a, _)| a.to_string()).unwrap_or("null".into()),
        debug_logits_argmax.map(|(_, b)| b.to_string()).unwrap_or("null".into()),
        run.mac_ok,
        run.step_ms,
        opt_f(mpc_decode_s_per_tok),
        opt_f(ref_prefill_ms),
        opt_f(ref_prefill_s_per_tok),
        ref_decode_ms.map(|v| format!("{v:?}")).unwrap_or("null".into()),
        opt_f(ref_decode_s_per_tok),
        opt_f(prefill_ratio),
        opt_f(decode_ratio),
        run.wall_ms,
        dev.unwrap_or_default(),
        debug_layer_errs.join(","),
        run.custodians.join(",")
    );
    if let Some(p) = super::arg(args, "--json") {
        std::fs::write(&p, json).map_err(|e| e.to_string())?;
        println!("wrote {p}");
    }
    Ok(())
}

/// The calibrated maxima one GDN layer's sites need (real units, over the calibration texts), with the factor-2 margin
/// applied by the mapping below, not here.
#[derive(Clone, Copy, Debug, Default)]
pub struct LayerCalib {
    /// Largest row sum of squares of the layer input `x0` (input norm), of `h1` (post norm).
    pub ss_in: f64,
    pub ss_post: f64,
    /// Largest per-head sum of squares of the core (gated norm) and of the conv-activated q/k rows.
    pub ss_core: f64,
    pub ss_qk: f64,
    /// Largest `|.|` at the spline inputs: conv output, `a`, `b`, `z`, MLP gate.
    pub conv: f64,
    pub a: f64,
    pub b: f64,
    pub z: f64,
    pub gate: f64,
}

/// `ceil(log2(v))` for `v > 0`.
fn clog2(v: f64) -> i32 {
    v.max(1e-30).log2().ceil() as i32
}

/// A token-norm site for rows with sums of squares below `ss` (margin 2 applied here): the input keeps `|x| < 2^25` after
/// dropping `pre` bits (`fx = 24 - pre = 25 - hx`, `hx = ceil(log2 sqrt(2 ss))`, capped at 24), the `rsqrt` table top
/// is `W = 2^ceil(log2(2 ss))` (at least 4), read at `fw = 2 fx` with `w < 2^(log2 W + fw + 1)`, and the output
/// `y = rsqrt(w)` at `fy = 19 + log2(W) / 2` (lowered if needed so that `x y g`, at most `gmax sqrt(D)` in size, stays
/// below `2^58` at its scale `2^(fx + fy + FNW)`). Layer 0 keeps `layer.rs`'s sites.
pub fn norm_site(ss: f64, gmax: f64, newton: usize) -> (super::layer::RsqrtSite, NormSite) {
    let lw = clog2(2.0 * ss).max(2) as u32;
    let hx = (lw + 1) / 2;
    // |x y g| <= gmax sqrt(D) (|x_i| y <= 1): its bits above 2^(fx + fy + FNW), kept within trunc_rns's 2^58
    let gbits = (clog2(gmax * (super::model::D as f64).sqrt()).max(0) + 1) as u32;
    // fy <= 27 keeps the Newton square of y (at 2^(2 fy + 2 y_int)) within 2^58, fy >= 20 its shifts positive
    let fy = (19 + lw / 2).clamp(20, 27);
    // the input gives up precision when the output budget is short: x y g at 2^(fx + fy + FNW) below 2^58
    let fx = 24u32.min(25 - hx.min(25)).min((58 - super::layer::FNW - fy).saturating_sub(gbits));
    assert!(fx >= 8, "norm site: sum of squares {ss} with norm weights up to {gmax} leaves {fx} input fraction bits");
    let pre = 24 - fx;
    let y_int = (3i32 - lw as i32 / 2 + 1).max(1) as u32;
    // the Newton steps read w at 2^fwn, at most its own scale 2^(2 fx)
    let rs = super::layer::RsqrtSite::new((1u64 << lw) as f64, 2 * fx, lw + 2 * fx + 1, fy, y_int, newton, (2 * fx).min(30));
    let site = NormSite { pre, vb_x: fx + hx + 1, vb_out: fx + fy + super::layer::FNW + gbits };
    (rs, site)
}

/// A SiLU table over `[-2^k, 2^k)` for inputs below `bound` (margin 2), and `k`: layer 0's `silu64` is `k = 6`.
pub fn silu_k(bound: f64, k0: u32) -> u32 {
    (clog2(2.0 * bound).max(0) as u32).max(k0)
}

/// A full-attention layer's mixer (`attn_rns.rs`, lane rns-attn) with its KV cache: positions follow the cache.
struct AttnRns {
    w: super::attn_rns::AttnLayer,
    cache: super::attn_rns::KvCache2,
}

impl super::model_rns::AttnMixer for AttnRns {
    fn mix(&mut self, p: &mut Party, x0: &Aw<ZmExt2>) -> Aw<ZmExt2> {
        let pos0 = self.cache.len();
        let y = super::attn_rns::run_attn_mixer_rns(p, &self.w, &x0.to_au2_ext(), &mut self.cache, pos0);
        (&y).into()
    }
}

/// Per-layer sites from the calibration (`model_full::Calib`, real units over the calibration texts, margin 2 in the
/// mappings): the input and post norms' scales and `rsqrt` tables ([`norm_site`]), the SiLU, sigmoid and gate
/// tables' windows widened to the observed inputs ([`silu_k`]), the q/k and gated-norm `rsqrt` table tops. A site whose
/// layer-0 window already covers its inputs keeps layer 0's table (so layer 0 is `layer.rs`'s plan exactly).
pub struct LayerSites {
    pub norm_in: Option<(super::layer::RsqrtSite, NormSite)>,
    pub norm_post: Option<(super::layer::RsqrtSite, NormSite)>,
    /// `k` of the SiLU table over `[-2^k, 2^k)` read by the conv output and by `z` (layer 0: 6), of the MLP's SiLU
    /// (layer 0: 4), of the sigmoid and gate tables (layer 0: 5).
    pub k_silu: u32,
    pub k_gate: u32,
    pub k_ab: u32,
    pub rs_qk: Option<super::layer::RsqrtSite>,
    pub rs_g: Option<super::layer::RsqrtSite>,
    /// Declared bounds (bits at their scales) of out_proj's output (`2^41`), `up` (`2^37`), `act` (`2^44`), `down`
    /// (`2^41`): the calibrated maximum with margin 2, at least layer 0's.
    pub vb_attn: u32,
    pub vb_up: u32,
    pub vb_act: u32,
    pub vb_down: u32,
}

fn site_hi(lc: &super::model_full::LayerCalib, name: &str) -> Option<f64> {
    lc.sites.get(name).map(|r| r.hi)
}

fn site_abs(lc: &super::model_full::LayerCalib, name: &str) -> Option<f64> {
    lc.sites.get(name).map(|r| r.abs())
}

/// The sites of layer `lc.layer` with norm weights of largest size `gin` (input norm) and `gpost` (post norm).
pub fn layer_sites(lc: &super::model_full::LayerCalib, gin: f64, gpost: f64) -> LayerSites {
    let ss_in = site_hi(lc, "x_ss").unwrap_or(0.0);
    let ss_post = site_hi(lc, "h1_ss").unwrap_or(0.0);
    // layer 0's input norm covers ss < 4 (table top), its post norm ss < 2048
    let norm_in = (2.0 * ss_in >= 4.0 - 4.0 / 64.0).then(|| norm_site(ss_in, gin, 2));
    let norm_post = (2.0 * ss_post >= 2048.0 - 32.0).then(|| norm_site(ss_post, gpost, 2));
    let k_silu = silu_k(site_abs(lc, "conv").unwrap_or(0.0).max(site_abs(lc, "z").unwrap_or(0.0)), 6);
    let k_gate = silu_k(site_abs(lc, "gate").unwrap_or(0.0), 4);
    let k_ab = silu_k(site_abs(lc, "a").unwrap_or(0.0).max(site_abs(lc, "b").unwrap_or(0.0)), 5);
    let qk = site_hi(lc, "q_ss").unwrap_or(0.0).max(site_hi(lc, "k_ss").unwrap_or(0.0));
    let rs_qk = (2.0 * qk >= 4096.0 - 64.0).then(|| {
        let lw = clog2(2.0 * qk) as u32;
        super::layer::RsqrtSite::new((1u64 << lw) as f64, 32, lw + 33, 20, 4, 16, 30)
    });
    let core = site_hi(lc, "core_ss").unwrap_or(0.0);
    let rs_g = (2.0 * core >= 128.0 - 2.0).then(|| {
        let lw = clog2(2.0 * core) as u32;
        assert!(lw + 45 <= 58, "layer {}: core sum of squares {core} needs a core pre-shift", lc.layer);
        super::layer::RsqrtSite::new((1u64 << lw) as f64, 44, lw + 45, 20, 7, 16, 36)
    });
    let vb = |name: &str, scale: u32, d: u32| site_abs(lc, name).map(|v| (scale as i32 + clog2(2.0 * v)).max(d as i32) as u32).unwrap_or(d);
    LayerSites { norm_in, norm_post, k_silu, k_gate, k_ab, rs_qk, rs_g, vb_attn: vb("attn", 41, 47), vb_up: vb("up", 37, 42), vb_act: vb("act", 44, 49), vb_down: vb("down", 41, 47) }
}

/// Apply `ls` to a GDN layer's plan and its plane-wise sites.
pub fn apply_gdn_sites(plan: &mut Plan, sites: &mut Sites, ls: &LayerSites, a_log: &[f32], dt_bias: &[f32]) {
    sites.vb_attn = ls.vb_attn;
    use dark_nonlin::vec_spline3pc::VecSplineTable;
    if let Some((rs, ns)) = &ls.norm_in {
        plan.rs_in = rs.clone();
        sites.norm_in = *ns;
    }
    if let Some(rs) = &ls.rs_qk {
        plan.rs_qk = rs.clone();
    }
    if let Some(rs) = &ls.rs_g {
        plan.rs_g = rs.clone();
    }
    let cfrac = layer::FN + layer::FROT + layer::FQ + layer::FCW;
    if ls.k_silu > 6 {
        let w = (1u64 << ls.k_silu) as f64;
        plan.silu64 = VecSplineTable::quad256(-w, 2.0 * w, silu);
        sites.conv_vb = cfrac + ls.k_silu;
        sites.z_vb = layer::FN + layer::FROT + layer::FQ + ls.k_silu;
        sites.conv_out = ls.k_silu + 1;
        sites.z_out = ls.k_silu + 1;
    }
    if ls.k_ab > 5 {
        let w = (1u64 << ls.k_ab) as f64;
        plan.sigmoid = VecSplineTable::quad256(-w, 2.0 * w, sigmoid);
        plan.gtabs = a_log
            .iter()
            .zip(dt_bias)
            .map(|(&al, &dt)| {
                let (al, dt) = (al as f64, dt as f64);
                VecSplineTable::quad256(-w, 2.0 * w, move |a| -al.exp() * softplus(a + dt))
            })
            .collect();
        sites.ab_vb = layer::FN + layer::FDW + ls.k_ab;
        // |g| <= exp(A) softplus(w + dt) < exp(A) (w + |dt| + 1)
        let gmax = a_log.iter().zip(dt_bias).map(|(&al, &dt)| (al as f64).exp() * (w + (dt as f64).abs() + 1.0)).fold(0f64, f64::max);
        sites.g_out = (clog2(gmax) + 1).max(6) as u32;
    }
}

/// Apply `ls` to a layer's MLP (both layer kinds).
pub fn apply_mlp_sites(m: &mut MlpR, ls: &LayerSites) {
    (m.vb_up, m.vb_act, m.vb_down) = (ls.vb_up, ls.vb_act, ls.vb_down);
    if let Some((rs, ns)) = &ls.norm_post {
        m.rs_post = rs.clone();
        m.norm_post = *ns;
    }
    if ls.k_gate > 4 {
        let w = (1u64 << ls.k_gate) as f64;
        m.silu16 = dark_nonlin::vec_spline3pc::VecSplineTable::quad256(-w, 2.0 * w, silu);
        m.gate_vb = layer::FN + layer::FROT + layer::FQ + ls.k_gate;
        m.gate_out = ls.k_gate + 1;
    }
}

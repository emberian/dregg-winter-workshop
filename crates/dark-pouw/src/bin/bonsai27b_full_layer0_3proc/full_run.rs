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
use super::mpc::ring::{Arith, Aw, Ring, Zm};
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
    }
}

/// The first `nlayers` decoder layers, the final norm and the LM head from the pack's `model.safetensors`, codes packed
/// (two bits per weight) in memory.
pub fn load_model(dir: &Path, nlayers: usize, attn: &mut dyn FnMut(&SafetensorsShard, usize) -> Result<Box<dyn super::model_rns::AttnMixer>, String>) -> Result<(ModelR, Vec<Box<dyn super::model_rns::AttnMixer>>), String> {
    let sh = SafetensorsShard::open(&dir.join("model.safetensors"))?;
    let mut layers = Vec::with_capacity(nlayers);
    let mut mixers = Vec::new();
    for i in 0..nlayers {
        if is_full_attention(i) {
            let mlp = Mlp::<PackedTernary>::load_as(&sh, i)?;
            mixers.push(attn(&sh, i)?);
            layers.push(LayerR::Attn { mlp: mlp_of(mlp), slot: mixers.len() - 1 });
        } else {
            let m = Layer0::<PackedTernary>::load_layer_as(&sh, i)?;
            let plan = Plan::from_layer(&m, |p: &PackedTernary| IntProj { codes: Vec::new(), q: Vec::new(), signs: p.signs.clone(), n: p.rows, k: p.cols });
            let Layer0 { qkv, z, out, gate, up, down, ln_post, .. } = m;
            let mlp = mlp_of(Mlp { ln_post, gate, up, down });
            let pr = PlanR::from_parts(&plan, proj_of(qkv), proj_of(z), proj_of(out), mlp, Sites::layer0());
            layers.push(LayerR::Gdn { plan, pr });
        }
    }
    let norm: Vec<f32> = f32s(&sh.read_raw("language_model.model.norm.weight")?);
    if norm.len() != D {
        return Err(format!("final norm: {} weights", norm.len()));
    }
    let norm_w = norm.iter().map(|&w| (w as f64 * (D as f64).sqrt() * (1u64 << layer::FNW) as f64).round() as i128).collect();
    let lm = proj_of(PackedTernary::load_named(&sh, "language_model.lm_head", VOCAB, D)?);
    let head = HeadR { rs: layer::rs_post_site(), site: NormSite { pre: 4, vb_x: 30, vb_out: 55 }, norm_w, lm, logit_shift: 37 - 12, logit_vb: 37 + 7 };
    Ok((ModelR { layers, head }, mixers))
}

/// Custodian side of `--full-model`.
pub fn full_custodian(mut p: Party, dir: &Path, nlayers: usize) -> Result<(), String> {
    let t_load = Instant::now();
    let mut attn_loader = |sh: &SafetensorsShard, i: usize| -> Result<Box<dyn super::model_rns::AttnMixer>, String> { Ok(Box::new(AttnRns { w: super::attn_rns::AttnLayer::load(sh, i)?, cache: super::attn_rns::KvCache2::new() })) };
    let (model, attn) = load_model(dir, nlayers, &mut attn_loader)?;
    let load_ms = t_load.elapsed().as_secs_f64() * 1e3;
    let tabs = CmpTables::new();
    let mut st = ModelState { gdn: Vec::new(), attn, tokens: 0 };
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    let mut steps = Vec::new();
    for k in 0u64.. {
        let hdr = p.net.client.recv().map_err(|e| e.to_string())?;
        if hdr == b"DONE" {
            break;
        }
        let t = u64::from_le_bytes(hdr[..8].try_into().map_err(|_| "bad step header")?) as usize;
        let (t0, (on0, off0, r0)) = (Instant::now(), traffic(&p));
        // masked input: auth3 of a fresh rho, its shares to the client, the public x0 - rho back
        p.net.set_stage("input_auth");
        let rho = p.input_mask_share_at_r::<Zm>(t * D, k);
        let ra = p.auth3_r::<Zm>(&rho);
        let mut rmsg = b"RHOS".to_vec();
        rmsg.extend(Zm::enc(&ra.v));
        rmsg.extend(Zm::enc(&ra.m));
        p.net.client.send(&rmsg).map_err(|e| e.to_string())?;
        let pub_in = Zm::dec(&p.net.client.recv().map_err(|e| e.to_string())?);
        if pub_in.len() != t * D {
            return Err("client sent a masked input of the wrong length".into());
        }
        let x0 = p.add_public_vec_r::<Zm>(&ra, &pub_in);
        let idx = step(&mut p, &model, &mut st, &tabs, &x0);
        p.flush();
        let ms = t0.elapsed().as_secs_f64() * 1e3;
        let mut iv = idx.v.clone();
        if p.fire("output") {
            iv[0] = Zm::add(iv[0], Zm::from_i128(1));
        }
        p.open_to_client_r::<Zm>("y", 0, &iv);
        p.send_output_macs_r::<Zm>(&idx);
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
    let msgs = recv3(links)?;
    let (tag, _, val) = zc.open(&msgs);
    if tag != "y" || val.len() != 1 {
        return Err(format!("expected the token opening, got {tag} with {} values", val.len()));
    }
    let macs = recv3(links)?;
    let mac_ok = macs.iter().all(|m| m.starts_with(b"MACS")) && zc.check_macs(&macs) && zc.plane_reject.is_none();
    let v = val[0] as f64;
    let token = if v >= 0.0 && v < VOCAB as f64 && v.fract() == 0.0 { Some(v as u32) } else { None };
    Ok(ClientStep { token, mac_ok })
}

#[allow(dead_code)]
fn _types(_: Aw<Zm>) {}

/// The outcome of one generation run at the client.
pub struct GenRun {
    pub tokens: Vec<u32>,
    pub mac_ok: Vec<bool>,
    pub step_ms: Vec<f64>,
    pub custodians: Vec<String>,
    pub wall_ms: f64,
}

/// Spawn three custodians with `--full-model`, run a prefill of `prompt` (its embedding rows) and `n_new - 1` decode
/// steps, and collect the tokens. `tamper`: `(class, custodian)` (`3`: all); `weaken`: checks off at every custodian.
pub fn generate(dir: &Path, threads: usize, nlayers: usize, prompt: &[u32], n_new: usize, tamper: Option<(&str, usize)>, weaken: Option<&str>) -> Result<GenRun, String> {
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
        if let Some((class, who)) = tamper {
            if who == i || who == 3 {
                c.args(["--tamper", class]);
            }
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
    let mut x = embed_rows(dir, prompt)?;
    for _ in 0..n_new {
        let t0 = Instant::now();
        let s = match client_step(&mut links, &x) {
            Ok(s) => s,
            Err(e) => return Err(abort(&mut children, e)),
        };
        step_ms.push(t0.elapsed().as_secs_f64() * 1e3);
        mac_ok.push(s.mac_ok);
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
    Ok(GenRun { tokens, mac_ok, step_ms, custodians, wall_ms: t_wall.elapsed().as_secs_f64() * 1e3 })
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
            (Some((f[0], f.get(1).and_then(|w| w.parse().ok()).ok_or("--deviate CLASS:WHO[:WEAKEN]")?)), f.get(2).map(|w| w.to_string()))
        }
    };
    println!("full model: {nlayers} layers, prompt {tp} tokens, {n_new} new, {threads} threads");
    // The cleartext greedy tokens of the same layers (f64/f32 reference, model_full.rs), with each step's top-2 margin.
    let reference = if args.iter().any(|a| a == "--ref") {
        let t0 = Instant::now();
        let m = super::model_full::FullModel::<PackedTernary>::load_as(&dir, nlayers)?;
        let g = super::model_full::greedy_with(&m, prompt, n_new)?;
        println!("reference: tokens {:?}, margins {:?} ({:.0} ms)", g.ids, g.margins, t0.elapsed().as_secs_f64() * 1e3);
        Some(g)
    } else {
        None
    };
    let run = generate(&dir, threads, nlayers, prompt, n_new, tamper, weaken.as_deref())?;
    println!("tokens {:?}; MACs {:?}; step ms {:?}", run.tokens, run.mac_ok, run.step_ms);
    let agree = reference.as_ref().map(|g| g.ids.iter().zip(&run.tokens).take_while(|(a, b)| a == b).count());
    if let (Some(g), Some(a)) = (&reference, agree) {
        println!("token agreement with the cleartext reference: {a} of {} (reference {:?})", run.tokens.len(), g.ids);
    }
    let json = format!(
        "{{\n\"benchmark\":\"bonsai27b_full_model_3proc\",\n\"layers\":{nlayers},\n\"prompt_ids\":{:?},\n\"tokens\":{:?},\n\"reference_tokens\":{:?},\n\"reference_margins\":{:?},\n\"agreeing_prefix\":{:?},\n\"client_mac_ok\":{:?},\n\"client_step_ms\":{:?},\n\"wall_ms\":{:.1},\n\"threads\":{threads},\n\"deviation\":{:?},\n\"custodians\":[{}]\n}}\n",
        prompt,
        run.tokens,
        reference.as_ref().map(|g| g.ids.clone()),
        reference.as_ref().map(|g| g.margins.clone()),
        agree,
        run.mac_ok,
        run.step_ms,
        run.wall_ms,
        dev.unwrap_or_default(),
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
    let fx = 24u32.min(25 - hx.min(25));
    let pre = 24 - fx;
    // |x y g| <= gmax sqrt(D) (|x_i| y <= 1): its bits above 2^(fx + fy + FNW), kept within trunc_rns's 2^58
    let gbits = (clog2(gmax * (super::model::D as f64).sqrt()).max(0) + 1) as u32;
    // fy <= 27 keeps the Newton square of y (at 2^(2 fy + 2 y_int)) within 2^58
    let fy = (19 + lw / 2).min(27).min(58 - super::layer::FNW - gbits - fx);
    let y_int = (3i32 - lw as i32 / 2 + 1).max(1) as u32;
    let rs = super::layer::RsqrtSite::new((1u64 << lw) as f64, 2 * fx, lw + 2 * fx + 1, fy, y_int, newton, 30);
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
    fn mix(&mut self, p: &mut Party, x0: &Aw<Zm>) -> Aw<Zm> {
        let pos0 = self.cache.len();
        let y = super::attn_rns::run_attn_mixer_rns(p, &self.w, &x0.to_au2(), &mut self.cache, pos0);
        (&y).into()
    }
}

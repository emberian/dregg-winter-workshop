//! Chat with SmolLM2-135M-Instruct through a chosen linear backend.
//!
//! ```text
//! dragon_chat [--prompt TEXT] [--backend clear|spray] [--loss F] [--byzantine F]
//!             [--max-new N] [--float] [--weight-bits B] [--act-bits B]
//!             [--steer-layer L] [--steer-token TEXT --steer-alpha A] [--ablate-token TEXT] [--probe-token TEXT]
//! ```
//! `--float` runs the f32 reference model instead of the quantized integer path. The steer, ablate and probe
//! flags edit and read the residual stream after layer `L` at the client, using the embedding of the first token
//! of TEXT as the direction; they cost no network bytes.

use std::io::Write;

use dragons_breath_condenser::backend::{SprayConfig, SprayedBackend};
use dragons_breath_condenser::tiny_llm::{
    default_model_dir, ClearBackend, FloatLinear, QuantConfig, QuantLinear, ResidualHook, SmolLm,
};

struct Args {
    prompt: String,
    backend: String,
    loss: f64,
    byzantine: f64,
    max_new: usize,
    float: bool,
    quant: QuantConfig,
    layer: usize,
    steer: Option<String>,
    alpha: f32,
    ablate: Option<String>,
    probe: Option<String>,
}

fn parse() -> Result<Args, String> {
    let mut a = Args {
        prompt: "What is the capital of France? Answer in one short sentence.".into(),
        backend: "clear".into(),
        loss: 0.25,
        byzantine: 0.10,
        max_new: 48,
        float: false,
        quant: QuantConfig::default(),
        layer: 0,
        steer: None,
        alpha: 4.0,
        ablate: None,
        probe: None,
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut val = |name: &str| it.next().ok_or_else(|| format!("{name} needs a value"));
        match flag.as_str() {
            "--prompt" => a.prompt = val("--prompt")?,
            "--backend" => a.backend = val("--backend")?,
            "--loss" => a.loss = val("--loss")?.parse().map_err(|e| format!("--loss: {e}"))?,
            "--byzantine" => a.byzantine = val("--byzantine")?.parse().map_err(|e| format!("--byzantine: {e}"))?,
            "--max-new" => a.max_new = val("--max-new")?.parse().map_err(|e| format!("--max-new: {e}"))?,
            "--weight-bits" => a.quant.weight_bits = val("--weight-bits")?.parse().map_err(|e| format!("{e}"))?,
            "--act-bits" => a.quant.act_bits = val("--act-bits")?.parse().map_err(|e| format!("{e}"))?,
            "--float" => a.float = true,
            "--steer-layer" => a.layer = val("--steer-layer")?.parse().map_err(|e| format!("{e}"))?,
            "--steer-token" => a.steer = Some(val("--steer-token")?),
            "--steer-alpha" => a.alpha = val("--steer-alpha")?.parse().map_err(|e| format!("{e}"))?,
            "--ablate-token" => a.ablate = Some(val("--ablate-token")?),
            "--probe-token" => a.probe = Some(val("--probe-token")?),
            "-h" | "--help" => {
                println!("usage: dragon_chat [--prompt TEXT] [--backend clear|spray] [--loss F] [--byzantine F] [--max-new N] [--float] [--weight-bits B] [--act-bits B] [--steer-layer L] [--steer-token TEXT] [--steer-alpha A] [--ablate-token TEXT] [--probe-token TEXT]");
                std::process::exit(0);
            }
            other => return Err(format!("unknown argument {other}")),
        }
    }
    Ok(a)
}

fn run() -> Result<(), String> {
    let a = parse()?;
    if a.backend != "clear" && a.backend != "spray" {
        return Err(format!("unknown backend {}", a.backend));
    }
    let dir = default_model_dir().map_err(|e| e.to_string())?;
    let m = SmolLm::load(&dir).map_err(|e| e.to_string())?;
    let direction = |text: &str| -> Result<Vec<f32>, String> {
        let id = *m.tok.encode(text).first().ok_or("empty direction text")?;
        m.core.embedding(id).map(<[f32]>::to_vec).ok_or_else(|| "token out of range".to_string())
    };
    let mut hook = if a.steer.is_some() || a.ablate.is_some() || a.probe.is_some() {
        let mut h = ResidualHook::new();
        if let Some(t) = &a.steer {
            h = h.steer(a.layer, a.alpha, direction(t)?);
        }
        if let Some(t) = &a.ablate {
            h = h.ablate(a.layer, &direction(t)?);
        }
        if let Some(t) = &a.probe {
            h = h.probe(a.layer, direction(t)?, 0.0);
        }
        Some(h)
    } else {
        None
    };
    eprintln!("prompt: {}", a.prompt);
    let mut n = 0usize;
    let mut show = |id: u32, secs: f64| {
        n += 1;
        eprintln!("  token {n:>3}  id {id:>5}  {:>8.1} ms", secs * 1000.0);
        let _ = std::io::stderr().flush();
    };
    let (text, ids) = if a.float {
        let mut lin = FloatLinear::load(&m.ck, &m.core.cfg).map_err(|e| e.to_string())?;
        m.chat_with(&mut lin, &a.prompt, a.max_new, &mut show, hook.as_mut()).map_err(|e| e.to_string())?
    } else {
        let qw = m.quantize(a.quant).map_err(|e| e.to_string())?;
        eprintln!("quantized: int{} weights, int{} activations", a.quant.weight_bits, a.quant.act_bits);
        for (p, strips, max, total, layers) in qw.strip_table() {
            eprintln!("  {:<10} {:>3} strips/layer x {layers} layers, max strip {max} B, {total} B/layer", p.name(), strips);
        }
        if a.backend == "spray" {
            let cfg = SprayConfig { loss: a.loss, byzantine: a.byzantine, ..SprayConfig::default() };
            let backend = SprayedBackend::new(&qw, cfg);
            let mut lin = QuantLinear { weights: &qw, backend };
            let r = m.chat_with(&mut lin, &a.prompt, a.max_new, &mut show, hook.as_mut()).map_err(|e| e.to_string())?;
            let st = &lin.backend.stats();
            eprintln!(
                "sprayed {} projections: strips <= {} B, upload {} B, return {} B ({:.2}x clear), {} bad answers caught, {} honest blamed",
                st.calls, st.max_strip_bytes, st.upload_bytes, st.return_bytes,
                st.return_bytes as f64 / st.clear_response_bytes as f64, st.slash_certs, st.honest_blamed
            );
            r
        } else {
            let mut lin = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
            m.chat_with(&mut lin, &a.prompt, a.max_new, &mut show, hook.as_mut()).map_err(|e| e.to_string())?
        }
    };
    println!("{text}");
    if let Some(h) = &hook {
        for r in &h.readings {
            eprintln!("  probe {} layer {} pos {:>3}: {:+.4}", r.probe, r.layer, r.pos, r.value);
        }
    }
    eprintln!("token ids: {ids:?}");
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(2);
    }
}

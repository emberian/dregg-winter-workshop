//! Chat with SmolLM2-135M-Instruct through a chosen linear backend.
//!
//! ```text
//! dragon_chat [--prompt TEXT] [--backend clear|spray] [--loss F] [--byzantine F]
//!             [--max-new N] [--float] [--weight-bits B] [--act-bits B]
//! ```
//! `--float` runs the f32 reference model instead of the quantized integer path.

use std::io::Write;

use dragons_breath_condenser::tiny_llm::{
    default_model_dir, ClearBackend, FloatLinear, QuantConfig, QuantLinear, SmolLm,
};

struct Args {
    prompt: String,
    backend: String,
    loss: f64,
    byzantine: f64,
    max_new: usize,
    float: bool,
    quant: QuantConfig,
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
            "-h" | "--help" => {
                println!("usage: dragon_chat [--prompt TEXT] [--backend clear|spray] [--loss F] [--byzantine F] [--max-new N] [--float] [--weight-bits B] [--act-bits B]");
                std::process::exit(0);
            }
            other => return Err(format!("unknown argument {other}")),
        }
    }
    Ok(a)
}

fn run() -> Result<(), String> {
    let a = parse()?;
    if a.backend == "spray" {
        // The sprayed backend is constructed by the condenser's backend module once it exists;
        // loss and byzantine fractions are its parameters.
        return Err(format!(
            "the spray backend is not wired into this binary yet (loss {}, byzantine {}); use --backend clear",
            a.loss, a.byzantine
        ));
    }
    if a.backend != "clear" {
        return Err(format!("unknown backend {}", a.backend));
    }
    let dir = default_model_dir().map_err(|e| e.to_string())?;
    let m = SmolLm::load(&dir).map_err(|e| e.to_string())?;
    eprintln!("prompt: {}", a.prompt);
    let mut n = 0usize;
    let mut show = |id: u32, secs: f64| {
        n += 1;
        eprintln!("  token {n:>3}  id {id:>5}  {:>8.1} ms", secs * 1000.0);
        let _ = std::io::stderr().flush();
    };
    let (text, ids) = if a.float {
        let mut lin = FloatLinear::load(&m.ck, &m.core.cfg).map_err(|e| e.to_string())?;
        m.chat(&mut lin, &a.prompt, a.max_new, &mut show).map_err(|e| e.to_string())?
    } else {
        let qw = m.quantize(a.quant).map_err(|e| e.to_string())?;
        eprintln!("quantized: int{} weights, int{} activations", a.quant.weight_bits, a.quant.act_bits);
        for (p, strips, max, total, layers) in qw.strip_table() {
            eprintln!("  {:<10} {:>3} strips/layer x {layers} layers, max strip {max} B, {total} B/layer", p.name(), strips);
        }
        let mut lin = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
        m.chat(&mut lin, &a.prompt, a.max_new, &mut show).map_err(|e| e.to_string())?
    };
    println!("{text}");
    eprintln!("token ids: {ids:?}");
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {e}");
        std::process::exit(2);
    }
}

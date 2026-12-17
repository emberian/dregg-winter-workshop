//! How far each candidate reference computation is from the float model.
//!
//! `cargo run --release -p dreggference-node --example numerics_probe -- <gguf> [tokens] [flags]`
//!
//! * `--seed <n>`: the draw seed of the reference text and every free run (default 0).
//! * `--export <file>`: write the model file of the reference computation
//!   (`probe::write_reference_model`, read by the Lean `infer-ref`) and exit.
//! * `--tokens-out <file>`: write the reference text's tokens (the input of each position) as
//!   little-endian `u32`s, for `infer-ref`, and exit.
//! * `--lean <file>`: the logits `infer-ref` wrote for those tokens become a candidate row
//!   (the other candidates are skipped). Its free-running
//!   agreement is read off the teacher-forced logits: while a candidate agrees its history is
//!   the reference's, so its own continuation first differs where its sample from those logits
//!   does.
//!
//! The reference is the float model: exact FP32 projections (`ClearFp32Backend`), exact FP32
//! delta-net state, platform transcendentals. Its continuation of a fixed prompt, sampled at
//! temperature 1 from fixed draws (a greedy continuation of this prompt repeats one sentence),
//! is the text every candidate is teacher-forced on, so errors do not compound across different
//! histories. Per candidate and position: top-1 agreement, top-5 overlap, mean and max absolute
//! logit error (and the max relative to the reference's logit range), KL(reference || candidate)
//! at temperature 1. Then each candidate's own continuation from the prompt under the same
//! draws, and the number of tokens it agrees with the reference before it first differs.
//!
//! Candidates ([`probe::Policy`]): 16-bit float tables (`bf16`, `fp16`), the 8-bit integer
//! design of `Dsig.Infer.Model`, and the served replay (`ChunkBuf` state, 10-bit column-quantized
//! activations, portable arithmetic, integer-quantized LM head).
use dreggference_node::bonsai_engine::probe::{write_reference_model, Half16, Policy};
use bonsai_model::layer_rns::ChunkBufConfig;
use dreggference_node::bonsai_engine::*;
use dreggference_node::gguf_import::ScaleQuantMode;
use dreggference_node::inference::InferenceError;
use std::path::Path;
use std::time::Instant;

const PROMPT: [u32; 5] = [760, 6511, 314, 9338, 369];
static SEED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
const Q: (ScaleQuantMode, u8) = (ScaleQuantMode::ColMaxNorm7, 10);

struct Served;
impl BonsaiProjectionBackend for Served {
    fn prepare_weight(&mut self, _: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        Ok(())
    }
    fn project_rotated(&mut self, w: &BonsaiPtq1Weight, x: &[f32], rows: usize) -> Result<Vec<f32>, InferenceError> {
        w.apply_col_quant_rows(x, rows, Q.0, Q.1)
    }
    fn stats(&self) -> BonsaiProjStats {
        BonsaiProjStats::default()
    }
}

#[derive(Clone, Copy)]
enum Candidate {
    Float,
    Probe(Policy),
    Served,
}

/// One forward position: the next-token logits after `token`.
fn step(
    m: &BonsaiGgufModel,
    c: Candidate,
    state: &mut BonsaiModelState,
    token: u32,
) -> Result<Vec<f32>, InferenceError> {
    Ok(match c {
        Candidate::Float => forward_tokens(m, &mut ClearFp32Backend::default(), state, &[token], false, None)?.1,
        Candidate::Probe(p) => forward_tokens_probe(m, &mut ClearFp32Backend::default(), state, &[token], p)?.1,
        Candidate::Served => {
            forward_tokens_verifiable(m, &mut Served, state, &[token], VerifiableTokenMode::ChunkBuf, false, Some(Q))?.1
        }
    })
}

fn fresh(m: &BonsaiGgufModel, c: Candidate) -> BonsaiModelState {
    match c {
        Candidate::Served => BonsaiModelState::new_for_model(m, ChunkBufConfig { chunk_size: 8, decayed_ef: true }),
        _ => BonsaiModelState::new_exact_fp32(&m.config),
    }
}

fn argmax(l: &[f32]) -> u32 {
    let mut best = 0;
    for (i, v) in l.iter().enumerate() {
        if *v > l[best] {
            best = i;
        }
    }
    best as u32
}

/// The draw of position `i` under draw seed `SEED` (`--seed`, default 0): a uniform in `[0, 1)`
/// from splitmix64.
fn draw(i: usize) -> f64 {
    let seed = SEED.load(std::sync::atomic::Ordering::Relaxed);
    let mut z = (i as u64).wrapping_add(1).wrapping_add(seed << 32).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    ((z ^ (z >> 31)) >> 11) as f64 / (1u64 << 53) as f64
}

/// Inverse-CDF sample of the softmax of `l` at temperature 1.
fn sample(l: &[f32], u: f64) -> u32 {
    let lp = log_softmax(l);
    let mut acc = 0.0;
    for (i, v) in lp.iter().enumerate() {
        acc += v.exp();
        if u < acc {
            return i as u32;
        }
    }
    argmax(l)
}

fn top5(l: &[f32]) -> Vec<usize> {
    let mut idx: Vec<usize> = (0..l.len()).collect();
    idx.select_nth_unstable_by(4, |a, b| l[*b].total_cmp(&l[*a]));
    idx.truncate(5);
    idx
}

fn log_softmax(l: &[f32]) -> Vec<f64> {
    let mx = l.iter().fold(f64::MIN, |a, &v| a.max(f64::from(v)));
    let z: f64 = l.iter().map(|&v| (f64::from(v) - mx).exp()).sum();
    l.iter().map(|&v| f64::from(v) - mx - z.ln()).collect()
}

#[derive(Default)]
struct Tally {
    n: usize,
    top1: usize,
    top5: usize,
    abs_sum: f64,
    abs_max: f64,
    rel_max: f64,
    kl_sum: f64,
    kl_max: f64,
}

impl Tally {
    fn add(&mut self, r: &[f32], c: &[f32]) {
        self.n += 1;
        self.top1 += usize::from(argmax(r) == argmax(c));
        let (tr, tc) = (top5(r), top5(c));
        self.top5 += tr.iter().filter(|i| tc.contains(i)).count();
        let range = r.iter().fold(f32::MIN, |a, &v| a.max(v)) - r.iter().fold(f32::MAX, |a, &v| a.min(v));
        let mut mx = 0f64;
        let mut sum = 0f64;
        for (a, b) in r.iter().zip(c) {
            let e = (f64::from(*a) - f64::from(*b)).abs();
            mx = mx.max(e);
            sum += e;
        }
        self.abs_sum += sum / r.len() as f64;
        self.abs_max = self.abs_max.max(mx);
        self.rel_max = self.rel_max.max(mx / f64::from(range));
        let (lr, lc) = (log_softmax(r), log_softmax(c));
        let kl: f64 = lr.iter().zip(&lc).map(|(a, b)| a.exp() * (a - b)).sum();
        self.kl_sum += kl;
        self.kl_max = self.kl_max.max(kl);
    }
}

fn flag(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1).cloned())
}

/// `infer-ref`'s logits: `positions` rows of `vocab` little-endian `binary32`s.
fn read_logits(path: &str, vocab: usize) -> Result<Vec<Vec<f32>>, Box<dyn std::error::Error>> {
    let b = std::fs::read(path)?;
    Ok(b.chunks_exact(4 * vocab)
        .map(|row| row.chunks_exact(4).map(|x| f32::from_le_bytes([x[0], x[1], x[2], x[3]])).collect())
        .collect())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let path = args.get(1).ok_or("usage: numerics_probe <gguf> [tokens] [--export F] [--tokens-out F] [--lean F]")?;
    let n: usize = args.get(2).filter(|a| !a.starts_with("--")).map(|s| s.parse()).transpose()?.unwrap_or(200);
    if let Some(s) = flag(&args, "--seed") {
        SEED.store(s.parse()?, std::sync::atomic::Ordering::Relaxed);
    }
    let t = Instant::now();
    let m = BonsaiGgufModel::load(Path::new(path), true)?;
    eprintln!("loaded {} in {:?}: {} layers, hidden {}", path, t.elapsed(), m.config.num_layers, m.config.hidden_size);
    if let Some(out) = flag(&args, "--export") {
        let mut f = std::io::BufWriter::new(std::fs::File::create(&out)?);
        write_reference_model(&m, &mut f)?;
        std::io::Write::flush(&mut f)?;
        eprintln!("wrote {out}");
        return Ok(());
    }

    // The reference text: the float model's greedy continuation.
    let t = Instant::now();
    let mut seq = PROMPT.to_vec();
    let mut reference = vec![];
    let mut st = fresh(&m, Candidate::Float);
    for i in 0..PROMPT.len() + n - 1 {
        let l = step(&m, Candidate::Float, &mut st, seq[i])?;
        if i + 1 >= seq.len() {
            seq.push(sample(&l, draw(i)));
        }
        reference.push(l);
    }
    eprintln!("reference: {} positions in {:?}", reference.len(), t.elapsed());
    println!("text: {:?}", m.decode_tokens_lossy(&seq));
    println!("tokens: {:?}", seq);
    if let Some(out) = flag(&args, "--tokens-out") {
        let fed: Vec<u8> = seq[..reference.len()].iter().flat_map(|t| t.to_le_bytes()).collect();
        std::fs::write(&out, fed)?;
        return Ok(());
    }
    let lean = flag(&args, "--lean").map(|f| read_logits(&f, m.config.vocab_size)).transpose()?;

    let all = [
        ("float (rerun)", Candidate::Float),
        ("bf16 tables", Candidate::Probe(Policy::Half(Half16::Bf16))),
        ("fp16 tables", Candidate::Probe(Policy::Half(Half16::Fp16))),
        ("int8 design", Candidate::Probe(Policy::Int8)),
        ("served replay", Candidate::Served),
    ];
    let candidates: Vec<_> = if lean.is_some() { Vec::new() } else { all.to_vec() };
    println!(
        "candidate\tpositions\ttop1\ttop5_overlap\tmean_abs_logit_err\tmax_abs_logit_err\tmax_err/logit_range\tmean_KL\tmax_KL\tfree_run_agree\tseconds"
    );
    for (name, c) in candidates {
        let t = Instant::now();
        let mut tally = Tally::default();
        let mut st = fresh(&m, c);
        for (i, r) in reference.iter().enumerate() {
            let l = step(&m, c, &mut st, seq[i])?;
            tally.add(r, &l);
        }
        // Free-running from the prompt under the same draws.
        let mut st = fresh(&m, c);
        let mut own = PROMPT.to_vec();
        let mut agree = None;
        for i in 0..PROMPT.len() + n - 1 {
            let l = step(&m, c, &mut st, own[i])?;
            if i + 1 >= own.len() {
                let tok = sample(&l, draw(i));
                if agree.is_none() && tok != seq[own.len()] {
                    agree = Some(own.len() - PROMPT.len());
                    break;
                }
                own.push(tok);
            }
        }
        let p = tally.n as f64;
        println!(
            "{name}\t{}\t{:.4}\t{:.4}\t{:.5}\t{:.4}\t{:.5}\t{:.3e}\t{:.3e}\t{}\t{:.0}",
            tally.n,
            tally.top1 as f64 / p,
            tally.top5 as f64 / (5.0 * p),
            tally.abs_sum / p,
            tally.abs_max,
            tally.rel_max,
            tally.kl_sum / p,
            tally.kl_max,
            agree.map_or(format!(">= {n}"), |a| a.to_string()),
            t.elapsed().as_secs_f64()
        );
    }
    if let Some(rows) = &lean {
        let mut tally = Tally::default();
        let mut agree = None;
        let mut quarters = [Tally::default(), Tally::default(), Tally::default(), Tally::default()];
        for (i, (r, l)) in reference.iter().zip(rows).enumerate() {
            tally.add(r, l);
            quarters[(4 * i / reference.len()).min(3)].add(r, l);
            if agree.is_none() && i + 1 >= PROMPT.len() && sample(l, draw(i)) != seq[i + 1] {
                agree = Some(i + 1 - PROMPT.len());
                // Where the draw falls: the reference token's CDF interval under both logits.
                let cdf = |l: &[f32], tok: u32| {
                    let lp = log_softmax(l);
                    let lo: f64 = lp[..tok as usize].iter().map(|v| v.exp()).sum();
                    (lo, lo + lp[tok as usize].exp())
                };
                let (rl, rh) = cdf(r, seq[i + 1]);
                let (cl, ch) = cdf(l, seq[i + 1]);
                eprintln!(
                    "first difference at position {i}: draw {:.9}, reference token {} interval [{rl:.9}, {rh:.9}) (candidate [{cl:.9}, {ch:.9})), distance of the draw to the nearer reference boundary {:.2e}",
                    draw(i),
                    seq[i + 1],
                    (draw(i) - rl).abs().min((draw(i) - rh).abs())
                );
            }
        }
        for (q, t) in quarters.iter().enumerate() {
            eprintln!(
                "quarter {q}: positions {} mean |logit error| {:.5} max {:.4} mean KL {:.3e}",
                t.n,
                t.abs_sum / t.n as f64,
                t.abs_max,
                t.kl_sum / t.n as f64
            );
        }
        let p = tally.n as f64;
        println!(
            "lean fp16 reference\t{}\t{:.4}\t{:.4}\t{:.5}\t{:.4}\t{:.5}\t{:.3e}\t{:.3e}\t{}\t-",
            tally.n,
            tally.top1 as f64 / p,
            tally.top5 as f64 / (5.0 * p),
            tally.abs_sum / p,
            tally.abs_max,
            tally.rel_max,
            tally.kl_sum / p,
            tally.kl_max,
            agree.map_or(format!(">= {}", tally.n + 1 - PROMPT.len()), |a| a.to_string()),
        );
    }
    Ok(())
}

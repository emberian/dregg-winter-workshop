// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real `Qwen/Qwen3.5-0.8B-Base` continual-memory epoch over the 3-custodian `C_127^(7)` `TM-HSS`.
//!
//! Usage: `qwen35_dark_continual [--model-dir <snapshot>] [--layer <0|1|2>] [--heads <1|2|4|8|16>]
//! [--seed <u64>] [--secret-seed <64 hex> --row-ledger <dir>] [--tau <cos>] [--dump-features <file>]`
//! (`--seed`: the verifier's public coins, printed; `--secret-seed`: every key, share and encryption, never
//! printed, fresh from the OS by default. A kept secret seed re-derives the same client keys on every run, so
//! it needs `--row-ledger`, the directory where their sample counts persist across runs.)
//! (`--model-dir` falls back to `$QWEN35_SNAPSHOT_DIR`).

use hfhss_benches::qwen35_bridge::{
    run_continual_experiment, snapshot_dir_from_env, Addressing, ExperimentConfig,
    ExperimentReport, PhaseMs, Qwen35Checkpoint, RecallStats, StepKind, ANSWER_PROBES, EPISODES,
    QWEN35_MAX_GDN_PREFIX_LAYER, V_SHIFT,
};
use hfhss_benches::{TmRng, GDN_EPOCH_STEPS, GDN_HEADS};
use std::collections::hash_map::RandomState;
use std::hash::BuildHasher;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

/// Directory match threshold on real-key cosine.
const DEFAULT_TAU: f32 = 0.99;

struct Args {
    model_dir: PathBuf,
    heads: usize,
    seed: u64,
    secret_seed: [u8; 32],
    tau: f32,
    layer: usize,
    dump: Option<PathBuf>,
}

/// `--secret-seed`: 64 hex digits. Every key, share, correlation and encryption of the run derives from it.
fn parse_secret_seed(hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 {
        return Err("--secret-seed takes 64 hex digits".into());
    }
    let mut out = [0u8; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|e| format!("--secret-seed: {e}"))?;
    }
    Ok(out)
}

fn parse_args() -> Result<Args, String> {
    let mut model_dir = None;
    let mut heads = GDN_HEADS;
    let mut seed = RandomState::new().hash_one(Instant::now());
    let mut secret_seed = TmRng::fresh_seed();
    let mut kept_seed = false;
    let mut ledger_dir: Option<PathBuf> = None;
    let mut tau = DEFAULT_TAU;
    let mut layer = QWEN35_MAX_GDN_PREFIX_LAYER;
    let mut dump = None;
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        let mut val = |name: &str| it.next().ok_or_else(|| format!("{name} needs a value"));
        match a.as_str() {
            "--model-dir" => model_dir = Some(PathBuf::from(val("--model-dir")?)),
            "--heads" => {
                heads = val("--heads")?
                    .parse()
                    .map_err(|e| format!("--heads: {e}"))?
            }
            "--seed" => seed = val("--seed")?.parse().map_err(|e| format!("--seed: {e}"))?,
            "--secret-seed" => {
                secret_seed = parse_secret_seed(&val("--secret-seed")?)?;
                kept_seed = true;
            }
            "--row-ledger" => ledger_dir = Some(PathBuf::from(val("--row-ledger")?)),
            "--tau" => tau = val("--tau")?.parse().map_err(|e| format!("--tau: {e}"))?,
            "--layer" => {
                layer = val("--layer")?
                    .parse()
                    .map_err(|e| format!("--layer: {e}"))?
            }
            "--dump-features" => dump = Some(PathBuf::from(val("--dump-features")?)),
            other => return Err(format!("unknown argument {other}")),
        }
    }
    match (kept_seed, &ledger_dir) {
        (true, None) => return Err("--secret-seed re-derives the same client keys on every run: pass --row-ledger <dir> so their sample counts persist".into()),
        (_, Some(dir)) => hfhss_benches::row_ledger::set_state_dir(dir).map_err(|e| format!("--row-ledger: {e}"))?,
        (false, None) => {}
    }
    let model_dir = model_dir
        .or_else(snapshot_dir_from_env)
        .ok_or("pass --model-dir <snapshot> or set QWEN35_SNAPSHOT_DIR")?;
    if !(1..=GDN_HEADS).contains(&heads) || !(heads * GDN_EPOCH_STEPS).is_power_of_two() {
        return Err("--heads must be 1, 2, 4, 8 or 16".into());
    }
    Ok(Args {
        model_dir,
        heads,
        seed,
        secret_seed,
        tau,
        layer,
        dump,
    })
}

fn summarize(ms: &[f64]) -> String {
    let n = ms.len() as f64;
    let mean = ms.iter().sum::<f64>() / n;
    let min = ms.iter().copied().fold(f64::INFINITY, f64::min);
    let max = ms.iter().copied().fold(0.0, f64::max);
    format!("mean {mean:8.3} | min {min:8.3} | max {max:8.3} ms")
}

fn recall_line(label: &str, r: &RecallStats) -> String {
    format!(
        "{label:<14} head-cos {:+.6} | concat-cos {:+.6} | top-1 {}/{} | ||y||/||v|| {:.3e}",
        r.head_cos, r.concat_cos, r.top1, r.probes, r.residual
    )
}

fn main() -> ExitCode {
    let args = match parse_args() {
        Ok(a) => a,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let ck = match Qwen35Checkpoint::open(&args.model_dir, args.layer) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: opening checkpoint: {e}");
            return ExitCode::FAILURE;
        }
    };
    println!(
        "load: tokenizer.json {:.1} ms | safetensors header {:.1} ms | GDN blocks 0..={} weights {:.1} ms | vocab {} BPE, max id {}",
        ck.load_ms.tokenizer_ms,
        ck.load_ms.shard_header_ms,
        ck.feature_layer(),
        ck.load_ms.weights_ms,
        ck.tokenizer.model_vocab_len,
        ck.tokenizer.max_token_id
    );
    if let Some(path) = &args.dump {
        return match dump_features(&ck, path) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("error: {e}");
                ExitCode::FAILURE
            }
        };
    }
    let mut all_ok = true;
    for addressing in [Addressing::Lsh, Addressing::Directory { tau: args.tau }] {
        let cfg = ExperimentConfig {
            addressing,
            heads: args.heads,
            seed: args.seed,
            secret_seed: args.secret_seed,
            forget: 1,
        };
        let t0 = Instant::now();
        match run_continual_experiment(&ck, &cfg) {
            Ok(r) => {
                print_report(&r, cfg.forget, t0.elapsed().as_secs_f64());
                all_ok &= r.honest_accepted
                    && r.tooth_y_share_rejected
                    && r.tooth_state_share_rejected
                    && r.tooth_sumcheck_rejected;
            }
            Err(e) => {
                eprintln!("error ({addressing:?}): {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    if all_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Raw little-endian `f32` `[episode][t][q|k|v][h][d]` of the feature layer, for comparing
/// against an independent reference implementation.
fn dump_features(ck: &Qwen35Checkpoint, path: &std::path::Path) -> Result<(), String> {
    let mut bytes = Vec::new();
    for (_, text) in EPISODES {
        let f = ck.extract_features(&ck.tokenizer.encode(text)?)?;
        let hd = GDN_HEADS * 128;
        for t in 0..f.len() {
            for x in [&f.q, &f.k, &f.v] {
                for v in &x[t * hd..(t + 1) * hd] {
                    bytes.extend_from_slice(&v.to_le_bytes());
                }
            }
        }
    }
    std::fs::write(path, bytes).map_err(|e| format!("write {}: {e}", path.display()))?;
    println!(
        "wrote layer-{} features to {}",
        ck.feature_layer(),
        path.display()
    );
    Ok(())
}

fn print_report(r: &ExperimentReport, forget: usize, total_s: f64) {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    println!("\n=== Qwen3.5-0.8B-Base continual memory over 3-custodian C_127^(7) TM-HSS | addressing {:?} ===", r.addressing);
    println!(
        "heads {} x 128x128 | q = 2^27 * p61 | T = {} steps/epoch | v scale 2^{} | seed {:#018x} | {} hw threads",
        r.heads, GDN_EPOCH_STEPS, V_SHIFT, r.seed, threads
    );
    println!("\n[frozen Qwen3.5 BF16 path, plaintext client: embedding -> GDN blocks below layer {} -> layer-{} mixer (q, k, v)]", r.feature_layer, r.feature_layer);
    for ep in &r.episodes {
        println!("  (a) episode {} {:?}", ep.name, ep.text);
        println!("      ids {:?}", ep.ids);
        println!("      pieces {:?}", ep.pieces);
        println!(
            "      tokenize {:.3} ms | frozen forward {:.3} ms",
            ep.tokenize_ms, ep.extract_ms
        );
    }
    println!(
        "  real gates (not used by the plastic memory): mean beta {:.4} | mean exp(g) {:.4}",
        r.mean_real_beta, r.mean_real_decay
    );
    println!(
        "  max |v| {:.4} -> max |S| {} (noise budget 128*|S| < 2^25 holds every step)",
        r.max_abs_v, r.max_abs_s
    );

    println!("\n[plastic state, 3 custodians]");
    println!(
        "  enrollment S_0 = 0 ({} heads): {:.1} ms",
        r.heads, r.enroll_ms
    );
    let b = r.baseline_ms;
    let nb = (EPISODES.len() * ANSWER_PROBES) as f64;
    println!(
        "  baseline read-only probes ({nb}): dealer {:.3} | client enc {:.3} | custodians {:.3} ms per probe",
        b.dealer / nb,
        b.client / nb,
        b.custodians / nb
    );
    let pick = |f: &dyn Fn(&StepKind) -> bool, g: &dyn Fn(&PhaseMs) -> f64| -> Vec<f64> {
        r.step_kinds
            .iter()
            .zip(&r.step_ms)
            .filter(|(k, _)| f(k))
            .map(|(_, m)| g(m))
            .collect()
    };
    let is_write = |k: &StepKind| matches!(k, StepKind::Write { .. });
    let any = |_: &StepKind| true;
    println!(
        "  {} writes + {} probes x 2 + {} unlearn + {} idle = {} steps",
        r.writes,
        EPISODES.len() * ANSWER_PROBES,
        r.step_kinds
            .iter()
            .filter(|k| matches!(k, StepKind::Unlearn { .. }))
            .count(),
        r.step_kinds
            .iter()
            .filter(|k| matches!(k, StepKind::Idle))
            .count(),
        r.step_kinds.len()
    );
    println!(
        "  (b) client RLWE encryption (ct_k + ct_q + v shares, all heads), write steps: {}",
        summarize(&pick(&is_write, &|m| m.client))
    );
    println!(
        "  (c) custodians p_t + Riesel lift + rank-1 Beaver update + y_t, write steps: {}",
        summarize(&pick(&is_write, &|m| m.custodians))
    );
    println!(
        "      custodians, all {} steps: {}",
        r.step_ms.len(),
        summarize(&pick(&any, &|m| m.custodians))
    );
    println!(
        "      dealer (fresh dkop/lift/Beaver correlations, offline), per step: {}",
        summarize(&pick(&any, &|m| m.dealer))
    );
    println!(
        "  bit-exact vs clear integer recurrence: {}/{} steps (p_t, u_t, y_t, final S)",
        r.bit_exact_steps, GDN_EPOCH_STEPS
    );
    println!(
        "  row overwrites during writes: {} (cross-episode {}) over {} head-writes | max cross-write real-key cos {:.4} | unmatched probe cues {}",
        r.overwrites,
        r.cross_episode_overwrites.len(),
        r.writes * r.heads,
        r.max_cross_key_cos,
        r.probe_misses
    );
    if r.cross_episode_overwrites.len() <= 4 {
        for c in &r.cross_episode_overwrites {
            let piece = |w: hfhss_benches::qwen35_bridge::WriteSpec| {
                let ep = &r.episodes[w.episode];
                format!("{}:{:?}->{:?}", ep.name, ep.pieces[w.t], ep.pieces[w.t + 1])
            };
            println!(
                "    head {:2}: {} took the row of {} (real-key cos {:.4})",
                c.head,
                piece(c.new),
                piece(c.prev),
                c.key_cos
            );
        }
    }

    println!(
        "\n[(d) recall, cue key -> next-token value, {} probes per episode]",
        ANSWER_PROBES
    );
    for (e, (name, _)) in EPISODES.iter().enumerate() {
        println!("  episode {name}");
        println!("    {}", recall_line("baseline S_0", &r.baseline[e]));
        println!("    {}", recall_line("post-adapt", &r.post_adapt[e]));
        println!("    {}", recall_line("post-unlearn", &r.post_unlearn[e]));
        println!(
            "    preservation cos(y_post-unlearn, y_post-adapt) {:+.6}",
            r.preservation[e]
        );
    }
    let fname = EPISODES[forget].0;
    println!("\n[(e) unlearning episode {fname}]");
    println!(
        "  rows zeroed by delta writes v = 0: {}",
        r.forget_rows_zeroed
    );
    println!(
        "  episode {fname} residual ||y||/||v|| {:.3e} | target projection |<y,v>|/||v||^2 {:.3e}",
        r.post_unlearn[forget].residual, r.forget_target_projection
    );
    let (eq, diff, expl) = r.unlearned_rows_vs_counterfactual;
    println!(
        "  unlearned S vs counterfactual clear Train(A + C): {eq} rows equal, {diff} differ ({expl} of them rows that {fname} had overwritten)"
    );

    println!("\n[(f) B61Ext5 reverse-time adjoint epoch proof over the executed trajectory]");
    println!(
        "  prover {:.3} ms | verifier {:.3} ms | proof {} bytes ({} sumcheck rounds over {} rank-1 pairs)",
        r.prove_ms,
        r.verify_ms,
        r.proof_bytes,
        r.sumcheck_rounds,
        r.heads * GDN_EPOCH_STEPS
    );
    println!("  honest trajectory accepted: {}", r.honest_accepted);
    println!(
        "  #tooth custodian-1 y_t share +1 rejected: {}",
        r.tooth_y_share_rejected
    );
    println!(
        "  #tooth custodian-2 S_T share +1 rejected: {}",
        r.tooth_state_share_rejected
    );
    println!(
        "  #tooth sumcheck round eval +1 rejected: {}",
        r.tooth_sumcheck_rejected
    );
    println!("\ntotal experiment wall time {total_s:.2} s");
}

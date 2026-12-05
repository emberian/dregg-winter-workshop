//! The CCE mediator pipeline, measured: `cargo run --release --example optcert_cce -- [seeds] [T...]`.
//!
//! One JSON line per (size, kind, seed, T): pool, the exact welfare-maximizing CCE over the pool
//! (dual simplex, float pivots then the exact basis solve), the δ = 1/2 margin LP by the dual
//! simplex and by PDHG, each rounded to the smallest passing dyadic denominator, and the exact
//! check of every weighting. Then CE lines per general seed at the small size, T = 64 and 512,
//! the secret-operation counts, and a roofline row per accelerator for one Hedge round.
use dsig_dark_coord::optcert::cce::*;
use dsig_dark_coord::optcert::lp::{GapBound, Q, q, q_frac, to_f64};
use num_traits::Zero;
use dsig_dark_coord::optcert::pdhg;
use dsig_dark_coord::optcert::simplex;
use dsig_dark_coord::optcert::solver::{Backend, Tighten};
use std::time::Instant;

const PIVOT_CAP: usize = 200_000;
/// PDHG iteration cap for the measurement (a certificate extraction, with an exact solve, every
/// 32 iterations).
const PDHG_CAP: usize = 4096;
/// The CE LP has up to `n·m·(m−1)` rows and the simplex keeps a dense `B⁻¹`: cap it lower.
const CE_PIVOT_CAP: usize = 20_000;

fn ms(t: Instant) -> f64 {
    (t.elapsed().as_secs_f64() * 1e3 * 1000.0).round() / 1000.0
}

fn f(v: &Q) -> f64 {
    (to_f64(v) * 1000.0).round() / 1000.0
}

/// `(k, welfare, weight bits, slack bits, support, check ms, pass)` of the smallest passing
/// dyadic rounding, as JSON fields.
fn rounded(g: &Polymatrix, pool: &[Profile], x: &[Q], exact_welfare: &Q, tag: &str) -> String {
    let t = Instant::now();
    match round_to_passing_dyadic(g, pool, x, Equilibrium::Cce, 30) {
        None => format!("\"{tag}_k\":null"),
        Some((k, mu)) => {
            let tr = ms(t);
            let tc = Instant::now();
            let pass = check_cce(g, &mu).is_ok();
            let tcheck = ms(tc);
            let wel = expected_welfare(g, &mu);
            let loss = if exact_welfare.is_zero() { 0.0 } else { to_f64(&((exact_welfare - &wel) / exact_welfare)) * 100.0 };
            format!(
                "\"{tag}_k\":{k},\"{tag}_welfare\":{},\"{tag}_loss_pct\":{:.3},\"{tag}_slack_bits\":{},\"{tag}_support\":{},\"{tag}_round_ms\":{tr},\"{tag}_check_ms\":{tcheck},\"{tag}_pass\":{pass}",
                f(&wel),
                loss,
                slack_bits(g, &mu, Equilibrium::Cce),
                mu.len()
            )
        }
    }
}

fn run(n: usize, m: usize, kind: GameKind, seed: u64, rounds: usize) {
    let g = make_game(seed, kind, n, m);
    let t = Instant::now();
    let pool = build_pool(&g, seed, rounds, 20);
    let t_pool = ms(t);
    let best_ne = pool.pure_ne.iter().map(|s| g.welfare(s)).max();
    let kind_s = format!("{kind:?}").to_lowercase();
    let mut out = format!(
        "{{\"kind\":\"{kind_s}\",\"n\":{n},\"m\":{m},\"seed\":{seed},\"T\":{rounds},\"pool\":{},\"pure_ne\":{},\"best_pure_ne_welfare\":{},\"pool_ms\":{t_pool}",
        pool.profiles.len(),
        pool.pure_ne.len(),
        best_ne.map_or("null".into(), |w| w.to_string())
    );
    // the exact welfare-maximizing CCE over the pool
    let mlp = margin_lp(&g, &pool.profiles, Equilibrium::Cce, &q(0)).expect("pool shapes");
    let t = Instant::now();
    let float = simplex::solve_float(&mlp.lp, None, PIVOT_CAP);
    let t_float = ms(t);
    let (basis, pivots) = match float {
        Ok(b) => b,
        Err(e) => {
            println!("{out},\"exact_error\":\"{e:?}\"}}");
            return;
        }
    };
    let t = Instant::now();
    let exact = simplex::solve(&mlp.lp, Some(&basis), 0).expect("the float basis is exactly optimal");
    let t_exact = ms(t);
    let mu = exact_weights(&pool.profiles, &exact.certificate.x);
    let t = Instant::now();
    let pass = check_cce(&g, &mu).is_ok();
    let t_check = ms(t);
    let w_exact = expected_welfare(&g, &mu);
    let den_bits = exact.certificate.x.iter().map(|v| v.denom().bits()).max().unwrap_or(0);
    let is_ce = check_ce(&g, &mu).is_ok();
    out += &format!(
        ",\"rows\":{},\"exempt_rows\":{},\"lp_float_ms\":{t_float},\"pivots\":{pivots},\"lp_exact_ms\":{t_exact},\"exact_support\":{},\"exact_den_bits\":{den_bits},\"exact_weight_bits\":{},\"exact_slack_bits\":{},\"exact_welfare\":{},\"exact_check_ms\":{t_check},\"exact_pass\":{pass},\"exact_is_ce\":{is_ce}",
        mlp.rows.len(),
        mlp.exempt,
        mu.len(),
        weight_bits(&mu),
        slack_bits(&g, &mu, Equilibrium::Cce),
        f(&w_exact)
    );
    // δ = 1/2: dual simplex vertex, then PDHG
    let delta = q_frac(1, 2);
    let mlp = margin_lp(&g, &pool.profiles, Equilibrium::Cce, &delta).expect("pool shapes");
    let t = Instant::now();
    match solve_margin_exact(&mlp, PIVOT_CAP) {
        Ok(r) => {
            out += &format!(",\"margin_lp_ms\":{},\"margin_welfare\":{},", ms(t), f(&(-r.verified.primal.clone())));
            out += &rounded(&g, &pool.profiles, &r.certificate.x, &w_exact, "simplex");
        }
        Err(e) => out += &format!(",\"margin_error\":\"{e:?}\""),
    }
    let t = Instant::now();
    let backend = Backend::Pdhg { options: pdhg::Options { max_iters: PDHG_CAP, check_every: 32, ..pdhg::Options::default() }, margin: q(0), tighten: Tighten::None, row_margin: q_frac(1, 8) };
    match solve_margin(&mlp, &backend, &GapBound::Relative(q_frac(1, 20))) {
        Ok(r) => {
            out += &format!(",\"pdhg_iters\":{},\"pdhg_ms\":{},\"pdhg_cert_bits\":{},", r.steps, ms(t), r.cert_bits);
            out += &rounded(&g, &pool.profiles, &r.certificate.x, &w_exact, "pdhg");
        }
        Err(e) => out += &format!(",\"pdhg_error\":\"{e:?}\""),
    }
    println!("{out}}}");
}

fn run_ce(n: usize, m: usize, seed: u64, rounds: usize) {
    let g = make_game(seed, GameKind::General, n, m);
    let pool = build_pool(&g, seed, rounds, 20);
    let mlp = margin_lp(&g, &pool.profiles, Equilibrium::Ce, &q(0)).expect("pool shapes");
    let t = Instant::now();
    let r = solve_margin_exact(&mlp, CE_PIVOT_CAP);
    let t_lp = ms(t);
    let head = format!(
        "{{\"kind\":\"ce\",\"n\":{n},\"m\":{m},\"seed\":{seed},\"T\":{rounds},\"pool\":{},\"rows\":{},\"exempt_rows\":{},\"lp_ms\":{t_lp}",
        pool.profiles.len(),
        mlp.rows.len(),
        mlp.exempt
    );
    match r {
        Ok(r) => {
            let mu = exact_weights(&pool.profiles, &r.certificate.x);
            let t = Instant::now();
            let pass = check_ce(&g, &mu).is_ok();
            println!(
                "{head},\"pivots\":{},\"support\":{},\"weight_bits\":{},\"welfare\":{},\"check_ms\":{},\"ce_pass\":{pass},\"cce_pass\":{}}}",
                r.steps,
                mu.len(),
                weight_bits(&mu),
                f(&expected_welfare(&g, &mu)),
                ms(t),
                check_cce(&g, &mu).is_ok()
            );
        }
        Err(e) => println!("{head},\"error\":\"{e:?}\"}}"),
    }
}

fn counts(n: usize, m: usize, rounds: usize, pool: usize, iters: usize, eq: Equilibrium) {
    let c = secret_counts(n, m, rounds, pool, iters, eq);
    println!(
        "{{\"kind\":\"secret_counts\",\"eq\":\"{eq:?}\",\"n\":{n},\"m\":{m},\"T\":{rounds},\"pool\":{pool},\"pdhg_iters\":{iters},\"hedge_products\":{},\"hedge_exps\":{},\"hedge_sample_comparisons\":{},\"table_lookups\":{},\"pdhg_products\":{},\"check_products\":{},\"check_range_checks\":{},\"sample_comparisons\":{}}}",
        c.hedge_products, c.hedge_exps, c.hedge_sample_comparisons, c.table_lookups, c.pdhg_products, c.check_products, c.check_range_checks, c.sample_comparisons
    );
}

/// Public datasheet figures: dense BF16 matrix TFLOP/s and HBM TB/s per chip. B300: NVIDIA
/// lists FP4 gains for Blackwell Ultra, not BF16, so BF16 is taken equal to B200's. TPU v7:
/// Google lists 4614 FP8 TFLOP/s; BF16 is taken as half.
const ACCEL: [(&str, f64, f64); 6] = [
    ("B200", 2250.0, 8.0),
    ("GB300 (B300)", 2250.0, 8.0),
    ("MI300X", 1307.0, 5.3),
    ("MI355X", 2500.0, 8.0),
    ("TPU v6e", 918.0, 1.64),
    ("TPU v7 (Ironwood)", 2307.0, 7.37),
];

/// One Hedge round of one game: `n(n−1)` matrix–vector products `pen_ij σ_j` (`2·n(n−1)m²`
/// flops); streaming the tables in BF16 is `2·n(n−1)m²` bytes, 1 flop per byte. Batching games
/// does not raise the intensity (each game has its own tables); batching *rounds* cannot, since
/// round `t + 1` needs round `t`'s strategies.
fn roofline(n: usize, m: usize) {
    let flops = 2.0 * (n * (n - 1) * m * m) as f64;
    let bytes = 2.0 * (n * (n - 1) * m * m) as f64;
    for (name, tflops, tbs) in ACCEL {
        let t_compute_ns = flops / (tflops * 1e12) * 1e9;
        let t_mem_ns = bytes / (tbs * 1e12) * 1e9;
        // games per chip-second if bandwidth bound and the tables stream once per round
        let rounds_per_s = 1e9 / t_mem_ns.max(t_compute_ns);
        println!(
            "{{\"kind\":\"roofline_hedge_round\",\"accel\":\"{name}\",\"n\":{n},\"m\":{m},\"flops\":{flops},\"bytes_bf16\":{bytes},\"intensity\":{:.2},\"compute_ns\":{:.4},\"memory_ns\":{:.3},\"game_rounds_per_s_bound\":{:.3e}}}",
            flops / bytes,
            t_compute_ns,
            t_mem_ns,
            rounds_per_s
        );
    }
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).filter_map(|s| s.parse().ok()).collect();
    let seeds = args.first().copied().unwrap_or(4) as u64;
    let ts = if args.len() > 1 { args[1..].to_vec() } else { vec![64, 512, 2048] };
    for (n, m) in [(10, 20), (20, 20)] {
        for kind in [GameKind::Potential, GameKind::General] {
            for seed in 0..seeds {
                for &t in &ts {
                    run(n, m, kind, seed, t);
                }
            }
        }
    }
    for seed in 0..seeds {
        for t in [64, 512] {
            run_ce(10, 20, seed, t);
        }
    }
    for (n, m) in [(10, 20), (20, 20)] {
        counts(n, m, 512, 512, 128, Equilibrium::Cce);
        counts(n, m, 512, 512, 128, Equilibrium::Ce);
        roofline(n, m);
    }
}

//! Regression gate between the schedule calculator and the Lean concrete-security development.
//!
//! `lean/Dsig/ConcreteSecurity/WhirShipped.lean` carries one line per parameter set, printed by
//! Lean from the schedules whose round-by-round bounds it proves and pinned there by
//! `#guard_msgs`. The Lean side is the reference: this test recomputes each line's schedule with
//! the calculator and requires the same line, so a calculator change that moves a query count, a
//! domain, a dimension or an out-of-domain count away from what Lean proved fails here. The line
//! also carries the round-by-round level in sixteenths of a bit, rounded down: Lean's from its
//! exact terms, the calculator's from its `f64` bits.

use dsig_whir::schedule::{DEFAULT_FOLD, DEFAULT_TARGET_BITS};
use dsig_whir::{Config, Regime, Schedule};

const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/WhirShipped.lean");

fn regime_name(r: Regime) -> &'static str {
    match r {
        Regime::UniqueDecoding => "UD",
        Regime::Johnson => "J",
        Regime::JohnsonLinear => "JL",
        Regime::ChaiFan => "CF",
    }
}

/// The numerator `j` of `eta = sqrt(rate) * j / 1024` (`0` outside the Johnson regimes).
fn eta_index(eta: f64, rate: f64) -> usize {
    (eta * 1024.0 / rate.sqrt()).round() as usize
}

fn line(plan: &str, s: &Schedule) -> String {
    let rounds: Vec<String> = s
        .rounds
        .iter()
        .map(|r| format!("{}:{}:{}:{}:{}:{}", r.fold_vars, r.log_domain, r.dim, r.queries, r.ood_next, eta_index(r.eta, r.rate)))
        .collect();
    format!(
        "whir regime={} plan={} n={} zk={} vars={} blind={} mask={} ood0={} final={}/{} k={} rbr_sixteenths={} rounds={}",
        regime_name(s.config.regime),
        plan,
        s.config.num_vars,
        s.config.zk as usize,
        s.vars,
        s.blind_cells,
        s.mask_dim,
        s.ood0,
        s.final_vars,
        s.final_dim,
        s.challenge_rounds,
        (16.0 * s.rbr_bits).floor() as usize,
        rounds.join(",")
    )
}

fn compute(plan: &str, regime: Regime, n: usize, zk: bool) -> Option<Schedule> {
    match plan {
        "default" => Schedule::cheapest_proven(n, DEFAULT_FOLD, DEFAULT_TARGET_BITS, zk).ok(),
        "regime" => Schedule::new(Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk }).ok(),
        "optimized" => Schedule::optimized(n, regime, DEFAULT_TARGET_BITS, zk).ok(),
        _ => None,
    }
}

fn field<'a>(l: &'a str, key: &str) -> &'a str {
    l.split(' ').find_map(|kv| kv.strip_prefix(key).and_then(|v| v.strip_prefix('='))).unwrap_or_else(|| panic!("no {key} in {l}"))
}

/// Recompute every pinned line whose plan satisfies `want` and require the same line.
fn compare_lines(want: impl Fn(&str) -> bool) -> usize {
    // The first line of a `#guard_msgs` docstring carries its `info: ` tag.
    let lines: Vec<&str> = LEAN
        .lines()
        .map(|l| l.trim().trim_start_matches("info: "))
        .filter(|l| l.starts_with("whir regime=") && want(field(l, "plan")))
        .collect();
    for l in &lines {
        let regime = match field(l, "regime") {
            "UD" => Regime::UniqueDecoding,
            "J" => Regime::Johnson,
            "JL" => Regime::JohnsonLinear,
            other => panic!("regime {other}"),
        };
        let plan = field(l, "plan");
        let n: usize = field(l, "n").parse().unwrap();
        let zk = field(l, "zk") == "1";
        let s = compute(plan, regime, n, zk).unwrap_or_else(|| panic!("no schedule for {l}"));
        assert_eq!(&line(plan, &s), l);
    }
    lines.len()
}

#[test]
fn lean_default_and_regime_lines_match_the_calculator() {
    assert_eq!(compare_lines(|plan| plan != "optimized"), 63);
}

/// The `Schedule::optimized` search takes minutes without optimisation.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow unoptimised; run with --release")]
fn lean_optimized_lines_match_the_calculator() {
    assert_eq!(compare_lines(|plan| plan == "optimized"), 17);
}

/// Prints candidate lines for the Lean table (`--ignored --nocapture`); Lean accepts a line only
/// if its own checks pass.
#[test]
#[ignore = "prints candidate lines; not a check"]
fn print_candidate_lines() {
    let ns: Vec<usize> = std::env::var("LEAN_WHIR_NS")
        .map(|v| v.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or_else(|_| (7..=30).collect());
    for &n in &ns {
        for zk in [false, true] {
            if let Some(s) = compute("default", Regime::UniqueDecoding, n, zk) {
                println!("{}", line("default", &s));
            }
        }
        if let Some(s) = compute("regime", Regime::JohnsonLinear, n, true) {
            println!("{}", line("regime", &s));
        }
        if n >= 11 {
            if let Some(s) = compute("optimized", Regime::JohnsonLinear, n, true) {
                println!("{}", line("optimized", &s));
            }
        }
    }
}

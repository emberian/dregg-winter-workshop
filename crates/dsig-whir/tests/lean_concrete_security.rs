//! Regression gate between the schedule calculator and the Lean concrete-security development.
//!
//! `lean/Dsig/ConcreteSecurity/WhirShipped.lean` carries one line per parameter set, printed by
//! Lean from the schedules whose round-by-round bounds it proves and pinned there by
//! `#guard_msgs`. The Lean side is the reference: this test recomputes each line's schedule with
//! the calculator and requires the same line, so a calculator change that moves a query count, a
//! domain, a dimension or an out-of-domain count away from what Lean proved fails here. The line
//! also carries the round-by-round level in sixteenths of a bit, rounded down: Lean's from its
//! exact terms, the calculator's from its `f64` bits; Lean's may be one sixteenth higher
//! (`assert_matches`).

use dsig_whir::pair::PairParams;
use dsig_whir::plans::{PAIR_PLANS, PLANS};
use dsig_whir::schedule::{PairSchedule, DEFAULT_FOLD, DEFAULT_TARGET_BITS};
use dsig_whir::{Config, Regime, Schedule};

const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/WhirShipped.lean");
const LEAN_JOINT_P256: &str = include_str!("../../../lean/Dsig/Crypto/JointP256Opening.lean");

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
    ) + &grind_suffix(s.rounds[0].grind_bits)
}

/// ` grind=<bits>` when the schedule grinds, else nothing (Lean's `line` and `pairLine`).
fn grind_suffix(bits: usize) -> String {
    if bits == 0 { String::new() } else { format!(" grind={bits}") }
}

fn round(r: &dsig_whir::schedule::RoundSpec) -> String {
    format!("{}:{}:{}:{}:{}:{}", r.fold_vars, r.log_domain, r.dim, r.queries, r.ood_next, eta_index(r.eta, r.rate))
}

fn round0_str(r: &dsig_whir::schedule::RoundSpec) -> String {
    format!("{}:{}:{}:{}:{}", r.fold_vars, r.log_domain, r.dim, r.queries, eta_index(r.eta, r.rate))
}

/// The descriptor line of a staggered 3-commitment opening (`PairParams::staggered`, commit `3752663`).
fn staggered_line(name: &str, p: &PairSchedule) -> String {
    let a = &p.single;
    let b = &p.b_single;
    let a0 = &a.rounds[0];
    let b0 = &b.rounds[0];
    let rm = p.rem.as_ref().expect("three-commitment staggered schedule");
    let r0 = &rm.single.rounds[0];
    let g: Vec<String> = p.g_rounds.iter().map(round).collect();
    format!(
        "whir-staggered name={} regime={} na={} nb={} nrem={} zk={} ooda={} oodb={} oodr={} g_ood={} mr={} final={}/{} k={} rbr_sixteenths={} a0={} b0={} rem0={} rounds={}",
        name,
        regime_name(p.config.regime),
        a.config.num_vars,
        b.config.num_vars,
        rm.single.config.num_vars,
        p.config.zk as usize,
        a.ood0,
        b.ood0,
        rm.single.ood0,
        p.g_ood,
        rm.merge_g_round,
        p.final_vars,
        p.final_dim,
        p.challenge_rounds,
        (16.0 * p.rbr_bits).floor() as usize,
        round0_str(a0),
        round0_str(b0),
        round0_str(r0),
        g.join(",")
    ) + &grind_suffix(a0.grind_bits)
}

/// The descriptor line of a pair opening: round 0 of the shared single schedule (without its
/// out-of-domain count, which is the single schedule's and not used by the pair), then the
/// rounds of the stacked oracle `G`.
fn pair_line(p: &PairSchedule) -> String {
    let s = &p.single;
    let g: Vec<String> = p.g_rounds.iter().map(round).collect();
    format!(
        "whir-pair regime={} n={} zk={} vars={} blind={} ood0={} g_ood={} final={}/{} k={} rbr_sixteenths={} r0={} rounds={}",
        regime_name(p.config.regime),
        p.config.num_vars,
        p.config.zk as usize,
        s.vars,
        s.blind_cells,
        s.ood0,
        p.g_ood,
        p.final_vars,
        p.final_dim,
        p.challenge_rounds,
        (16.0 * p.rbr_bits).floor() as usize,
        {
            let r = &s.rounds[0];
            format!("{}:{}:{}:{}:{}", r.fold_vars, r.log_domain, r.dim, r.queries, eta_index(r.eta, r.rate))
        },
        g.join(",")
    ) + &grind_suffix(s.rounds[0].grind_bits)
}

/// `shipped`: the plan table (`WhirParams::new`); `regime`: `WhirParams::with_regime`
/// (`dsig-ring-switch`); `optimized`: `Schedule::optimized` (`dsig-dark-coord`).
fn compute(plan: &str, regime: Regime, n: usize, zk: bool) -> Option<Schedule> {
    match plan {
        "shipped" => Schedule::shipped(n, zk).ok(),
        "regime" => Schedule::new(Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk }).ok(),
        "optimized" => Schedule::optimized(n, regime, DEFAULT_TARGET_BITS, zk).ok(),
        _ => None,
    }
}

/// A pinned line against the calculator's: equal except `rbr_sixteenths`, where Lean's level,
/// from the exact terms over `|E| = p^5`, may be one sixteenth above the calculator's, which
/// credits the field with `FIELD_BITS < log2 |E|` (by 0.0024 bits) and so rounds a level that
/// sits just above a sixteenth down past it. Lean's level is never below the calculator's.
fn assert_matches(lean: &str, rust: &str) {
    let strip = |l: &str| l.split(' ').filter(|kv| !kv.starts_with("rbr_sixteenths=")).collect::<Vec<_>>().join(" ");
    assert_eq!(strip(lean), strip(rust), "protocol data differs");
    let lv: usize = field(lean, "rbr_sixteenths").parse().unwrap();
    let rv: usize = field(rust, "rbr_sixteenths").parse().unwrap();
    assert!(rv <= lv && lv <= rv + 1, "level: Lean {lv}, calculator {rv}\n{lean}");
}

fn field<'a>(l: &'a str, key: &str) -> &'a str {
    l.split(' ').find_map(|kv| kv.strip_prefix(key).and_then(|v| v.strip_prefix('='))).unwrap_or_else(|| panic!("no {key} in {l}"))
}

/// The sizes `n` of the pinned lines of a plan, sorted (a duplicated or missing size shows).
fn pinned_sizes(plan: &str) -> Vec<usize> {
    let mut ns: Vec<usize> = LEAN
        .lines()
        .map(|l| l.trim().trim_start_matches("info: "))
        .filter(|l| l.starts_with("whir regime=") && field(l, "plan") == plan)
        .map(|l| field(l, "n").parse().unwrap())
        .collect();
    ns.sort_unstable();
    ns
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
        assert_matches(l, &line(plan, &s));
    }
    lines.len()
}

/// Every row of the plan table is pinned, and every pinned row is a table row.
#[test]
fn lean_shipped_and_regime_lines_match_the_calculator() {
    assert_eq!(compare_lines(|plan| plan == "shipped"), PLANS.len());
    let mut pinned: Vec<(usize, bool)> = LEAN
        .lines()
        .map(|l| l.trim().trim_start_matches("info: "))
        .filter(|l| l.starts_with("whir regime=") && field(l, "plan") == "shipped")
        .map(|l| (field(l, "n").parse().unwrap(), field(l, "zk") == "1"))
        .collect();
    pinned.sort_unstable();
    let mut table: Vec<(usize, bool)> = PLANS.iter().map(|p| (p.num_vars, p.zk)).collect();
    table.sort_unstable();
    assert_eq!(pinned, table, "the pinned single rows are exactly the plan table");
    assert_eq!(compare_lines(|plan| plan == "regime"), 16);
    assert_eq!(pinned_sizes("regime"), (8..=23).collect::<Vec<_>>());
}

/// Every shipped pair (`PairParams::shipped`, `dsig-piop`'s hiding openings) is pinned.
#[test]
fn lean_pair_lines_match_the_calculator() {
    let lines: Vec<&str> = LEAN
        .lines()
        .map(|l| l.trim().trim_start_matches("info: "))
        .filter(|l| l.starts_with("whir-pair "))
        .collect();
    for l in &lines {
        let n: usize = field(l, "n").parse().unwrap();
        let p = PairParams::shipped(n).unwrap_or_else(|e| panic!("no pair for {l}: {e:?}"));
        assert_matches(l, &pair_line(&p.schedule));
    }
    let mut pinned: Vec<usize> = lines.iter().map(|l| field(l, "n").parse().unwrap()).collect();
    pinned.sort_unstable();
    let mut table: Vec<usize> = PAIR_PLANS.iter().map(|p| p.num_vars).collect();
    table.sort_unstable();
    assert_eq!(pinned, table, "the pinned pairs are exactly the pair table");
}

/// Both deployed `3752663` staggered 3-commitment linked P-256 schedules (`PairParams::staggered`)
/// match the exact parameters proved `≥ 128b` QROM-sound in `Dsig/Crypto/JointP256Opening.lean`.
#[test]
fn lean_staggered_p256_lines_match_the_calculator() {
    let lines: Vec<&str> = LEAN_JOINT_P256
        .lines()
        .map(|l| l.trim().trim_start_matches("info: "))
        .filter(|l| l.starts_with("whir-staggered "))
        .collect();
    assert_eq!(lines.len(), 2, "expected both linked P-256 staggered schedules pinned in Lean");
    for l in &lines {
        let name = field(l, "name");
        let na: usize = field(l, "na").parse().unwrap();
        let nb: usize = field(l, "nb").parse().unwrap();
        let nrem: usize = field(l, "nrem").parse().unwrap();
        let p = PairParams::staggered(na, nb, Some(nrem))
            .unwrap_or_else(|e| panic!("no staggered schedule for {l}: {e:?}"));
        assert_matches(l, &staggered_line(name, &p.schedule));
    }
    let mut names: Vec<&str> = lines.iter().map(|l| field(l, "name")).collect();
    names.sort_unstable();
    assert_eq!(names, vec!["p256_linked_joint", "p256_linked_legacy"]);
}

/// The `Schedule::optimized` search takes minutes without optimisation.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow unoptimised; run with --release")]
fn lean_optimized_lines_match_the_calculator() {
    assert_eq!(compare_lines(|plan| plan == "optimized"), 20);
    assert_eq!(pinned_sizes("optimized"), (11..=30).collect::<Vec<_>>());
}

/// Prints candidate lines for the Lean table (`--ignored --nocapture`); Lean accepts a line only
/// if its own checks pass.
#[test]
#[ignore = "prints candidate lines; not a check"]
fn print_candidate_lines() {
    let ns: Vec<usize> = std::env::var("LEAN_WHIR_NS")
        .map(|v| v.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or_else(|_| (7..=30).collect());
    for p in PLANS.iter().filter(|p| ns.contains(&p.num_vars)) {
        let s = Schedule::shipped(p.num_vars, p.zk).expect("table row builds");
        println!("{}", line("shipped", &s));
    }
    for p in PAIR_PLANS.iter().filter(|p| ns.contains(&p.num_vars)) {
        println!("{}", pair_line(&PairParams::shipped(p.num_vars).expect("pair row builds").schedule));
    }
    for (name, na, nb, nrem) in [
        ("p256_linked_joint", 21, 19, Some(14)),
        ("p256_linked_legacy", 20, 20, Some(18)),
    ] {
        let p = PairParams::staggered(na, nb, nrem).expect("staggered linked P-256 schedule builds");
        println!("{}", staggered_line(name, &p.schedule));
    }
    for &n in &ns {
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

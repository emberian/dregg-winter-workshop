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

use dsig_whir::merkle;
use dsig_whir::pair::PairParams;
use dsig_whir::plans::{PAIR_PLANS, PLANS};
use dsig_whir::schedule::{
    classical_bits, qipm_sponge_collision_bits, qrom_bits, qrom_cpo_bits, PairSchedule,
    DEFAULT_FOLD, DEFAULT_TARGET_BITS, DIGEST_BITS, DIGEST_BYTES, LOG_QUERY_BUDGET,
    QROM_MERKLE_CONST,
};
use dsig_whir::{Config, Regime, Schedule};

const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/WhirShipped.lean");

/// Extract lines starting with `prefix` strictly from `/-- ... -/` docblocks immediately followed
/// by `#guard_msgs in`, ensuring only Lean kernel-verified `#eval` output is accepted.
fn guard_msgs_lines<'a>(src: &'a str, prefix: &str) -> Vec<&'a str> {
    let lines: Vec<&'a str> = src.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if lines[i].trim() == "/--" {
            let start = i + 1;
            let mut end = start;
            while end < lines.len() && lines[end].trim() != "-/" {
                end += 1;
            }
            if end + 1 < lines.len() && lines[end + 1].trim() == "#guard_msgs in" {
                for &raw in &lines[start..end] {
                    let l = raw.trim().trim_start_matches("info: ");
                    if l.starts_with(prefix) {
                        out.push(l);
                    }
                }
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    out
}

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

/// One round of a descriptor line: `fold:logDomain:dim:queries:oodNext:eta`.
fn round(r: &dsig_whir::schedule::RoundSpec) -> String {
    format!("{}:{}:{}:{}:{}:{}", r.fold_vars, r.log_domain, r.dim, r.queries, r.ood_next, eta_index(r.eta, r.rate))
}

fn line(plan: &str, s: &Schedule) -> String {
    let rounds: Vec<String> = s.rounds.iter().map(round).collect();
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
    let mut ns: Vec<usize> = guard_msgs_lines(LEAN, "whir regime=")
        .into_iter()
        .filter(|l| field(l, "plan") == plan)
        .map(|l| field(l, "n").parse().unwrap())
        .collect();
    ns.sort_unstable();
    ns
}

/// Recompute every pinned line whose plan satisfies `want` and require the same line.
fn compare_lines(want: impl Fn(&str) -> bool) -> usize {
    let lines: Vec<&str> = guard_msgs_lines(LEAN, "whir regime=")
        .into_iter()
        .filter(|l| want(field(l, "plan")))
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
    let mut pinned: Vec<(usize, bool)> = guard_msgs_lines(LEAN, "whir regime=")
        .into_iter()
        .filter(|l| field(l, "plan") == "shipped")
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
    let lines = guard_msgs_lines(LEAN, "whir-pair ");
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

/// Programmatic security-envelope verification: all shipped single and pair schedules use 400-bit
/// (`50 B`) Merkle digests and meet `>= 128b` QROM (with `[CDHZ25]` BHT Merkle collision charged),
/// `>= 128b` QIPM sponge-collision CPO, and `>= 200b` classical ROM.
#[test]
fn shipped_schedules_meet_400bit_merkle_qrom_and_rom_bounds() {
    assert_eq!(merkle::DIGEST_BYTES, 50);
    assert_eq!(DIGEST_BYTES, 50);
    assert_eq!(DIGEST_BITS, 400.0);

    let merkle_bht_bits = DIGEST_BITS - QROM_MERKLE_CONST - 3.0 * LOG_QUERY_BUDGET;
    assert!(merkle_bht_bits >= 195.0, "400-bit Merkle BHT term dropped to {merkle_bht_bits}");
    let merkle_256_bht_bits = 256.0 - QROM_MERKLE_CONST - 3.0 * LOG_QUERY_BUDGET;
    assert!(
        merkle_256_bht_bits < 56.0,
        "256-bit Merkle BHT collision bound must remain < 56 bits at 2^64 queries"
    );
    assert!(
        qipm_sponge_collision_bits(LOG_QUERY_BUDGET, 100_000) >= 195.0,
        "400-bit QIPM sponge collision security must exceed 195 bits"
    );

    for p in PLANS {
        let s = Schedule::shipped(p.num_vars, p.zk).expect("shipped plan builds");
        let qb = qrom_bits(s.rbr_bits, s.challenge_rounds, LOG_QUERY_BUDGET);
        let cb = classical_bits(s.rbr_bits, LOG_QUERY_BUDGET);
        let cpo = qrom_cpo_bits(s.rbr_bits, s.challenge_rounds, LOG_QUERY_BUDGET, 100_000);
        assert!(s.rbr_bits >= 264.0, "n={} zk={} rbr={}", p.num_vars, p.zk, s.rbr_bits);
        assert!(qb >= 128.0, "n={} zk={} qrom={qb}", p.num_vars, p.zk);
        assert!(cb >= 200.0, "n={} zk={} rom={cb}", p.num_vars, p.zk);
        assert!(cpo >= 128.0, "n={} zk={} cpo={cpo}", p.num_vars, p.zk);
    }
    for p in PAIR_PLANS {
        let pair = PairParams::shipped(p.num_vars).expect("pair plan builds");
        let s = &pair.schedule;
        let qb = qrom_bits(s.rbr_bits, s.challenge_rounds, LOG_QUERY_BUDGET);
        let cb = classical_bits(s.rbr_bits, LOG_QUERY_BUDGET);
        let cpo = qrom_cpo_bits(s.rbr_bits, s.challenge_rounds, LOG_QUERY_BUDGET, 100_000);
        assert!(s.rbr_bits >= 264.0, "pair n={} rbr={}", p.num_vars, s.rbr_bits);
        assert!(qb >= 128.0, "pair n={} qrom={qb}", p.num_vars);
        assert!(cb >= 200.0, "pair n={} rom={cb}", p.num_vars);
        assert!(cpo >= 128.0, "pair n={} cpo={cpo}", p.num_vars);
    }
}

/// The `Schedule::optimized` search takes minutes without optimisation.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow unoptimised; run with --release")]
fn lean_optimized_lines_match_the_calculator() {
    assert_eq!(compare_lines(|plan| plan == "optimized"), 20);
    assert_eq!(pinned_sizes("optimized"), (11..=30).collect::<Vec<_>>());
}

fn lean_regime(r: Regime) -> &'static str {
    match r {
        Regime::UniqueDecoding => ".uniqueDecoding",
        Regime::Johnson => ".johnson",
        Regime::JohnsonLinear => ".johnsonLinear",
        Regime::ChaiFan => ".chaiFan",
    }
}

/// A round of a Lean row: `(fold,logDomain,queries,oodNext,eta)`.
fn lean_round(r: &dsig_whir::schedule::RoundSpec) -> String {
    format!("({},{},{},{},{})", r.fold_vars, r.log_domain, r.queries, r.ood_next, eta_index(r.eta, r.rate))
}

/// ` <bits>` when the schedule grinds, else nothing (the optional last argument of Lean's builders).
fn lean_grind(bits: usize) -> String {
    if bits == 0 { String::new() } else { format!(" {bits}") }
}

/// The schedule as a row of `WhirShipped.lean`: `buildWithDomains regime n zk ood0 [rounds] grind`.
fn lean_row(s: &Schedule) -> String {
    let rounds: Vec<String> = s.rounds.iter().map(lean_round).collect();
    format!(
        "buildWithDomains {} {} {} {} [{}]{}",
        lean_regime(s.config.regime),
        s.config.num_vars,
        s.config.zk,
        s.ood0,
        rounds.join(","),
        lean_grind(s.rounds[0].grind_bits)
    )
}

/// The pair as a row of `WhirShipped.lean`: `buildPairWithDomains regime n zk d0 ood0 (k0,t0,eta0) gOod [rounds] grind`.
fn lean_pair_row(p: &PairSchedule) -> String {
    let r = &p.single.rounds[0];
    let g: Vec<String> = p.g_rounds.iter().map(lean_round).collect();
    format!(
        "buildPairWithDomains {} {} {} {} {} ({},{},{}) {} [{}]{}",
        lean_regime(p.config.regime),
        p.config.num_vars,
        p.config.zk,
        r.log_domain,
        p.single.ood0,
        r.fold_vars,
        r.queries,
        eta_index(r.eta, r.rate),
        p.g_ood,
        g.join(","),
        lean_grind(r.grind_bits)
    )
}

/// Prints candidate lines for the Lean table (`--ignored --nocapture`), each descriptor line
/// followed by the row it is built from (`lean: ...`); Lean accepts a line only if its own checks
/// pass. Then the `Everyday80` rows of `SecurityTier.lean`.
#[test]
#[ignore = "prints candidate lines; not a check"]
fn print_candidate_lines() {
    let ns: Vec<usize> = std::env::var("LEAN_WHIR_NS")
        .map(|v| v.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or_else(|_| (7..=30).collect());
    for p in PLANS.iter().filter(|p| ns.contains(&p.num_vars)) {
        let s = Schedule::shipped(p.num_vars, p.zk).expect("table row builds");
        println!("{}\nlean: (\"shipped\", {}),", line("shipped", &s), lean_row(&s));
    }
    for p in PAIR_PLANS.iter().filter(|p| ns.contains(&p.num_vars)) {
        let pair = PairParams::shipped(p.num_vars).expect("pair row builds").schedule;
        println!("{}\nlean: {},", pair_line(&pair), lean_pair_row(&pair));
    }
    for &n in &ns {
        if let Some(s) = compute("regime", Regime::JohnsonLinear, n, true) {
            println!("{}\nlean: (\"regime\", {}),", line("regime", &s), lean_row(&s));
        }
    }
    for &n in &ns {
        if n >= 11 {
            if let Some(s) = compute("optimized", Regime::JohnsonLinear, n, true) {
                println!("{}\nlean: (\"optimized\", {}),", line("optimized", &s), lean_row(&s));
            }
        }
    }
    for n in 8..=20 {
        let s = Schedule::for_tier(n, true, dsig_whir::SecurityTier::Everyday80).expect("tier row builds");
        println!("everyday80: {},", lean_row(&s));
    }
    // The zero-knowledge rows of `WhirKeccakKatData.lean` (`examples/evm_whir_fixtures.rs` writes the file)
    // and the profile of `Jsp2WhirPublic.lean` (the public-prefix opening of `dreggference-wire`).
    let jsp2 = dsig_whir::evm::EvmProfile { tier: dsig_whir::evm::EvmTier::Johnson128, num_vars: 14, zk: true };
    let jsp2_params =
        dsig_whir::WhirParams::with_plan_domains_grinding(jsp2.config(), vec![23, 22, 21], vec![5, 3, 2], jsp2.tier.grind_bits())
            .expect("jsp2 plan builds");
    let evm = dsig_whir::evm::EvmProfile::all().filter(|p| p.zk).map(|prof| (prof.name(), prof.params().expect("EVM profile builds")));
    for (name, params) in evm.chain([("jsp2_n14_johnson128_zk".to_string(), jsp2_params)]) {
        let s = &params.schedule;
        let vk: String = dsig_whir::evm::vk_digest(&params).iter().map(|b| format!("{b:02x}")).collect();
        let rounds: Vec<String> =
            s.rounds.iter().map(|r| format!("({}, {}, {}, {})", r.fold_vars, r.log_domain, r.queries, r.ood_next)).collect();
        println!(
            "evm:   {{ name := \"{}\", vk := 0x{}, numVars := {}, zk := {}, vars := {}, blindCells := {}, maskDim := {},\n    regimeTag := {}, ood0 := {}, grind := {}, finalVars := {}, finalDim := {},\n    rounds := [{}] }}",
            name, vk, s.config.num_vars, s.config.zk, s.vars, s.blind_cells, s.mask_dim, s.config.regime.tag(), s.ood0,
            s.rounds[0].grind_bits, s.final_vars, s.final_dim, rounds.join(", ")
        );
    }
}

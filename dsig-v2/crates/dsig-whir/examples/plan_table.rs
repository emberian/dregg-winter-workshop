//! `plan_table [n_min n_max [grind_bits]]`: generates `crates/dsig-whir/src/plans.rs`.
//! `plan_table lift [n_min n_max]`: generates its `LIFT_PLANS`, and after them the rows of
//! `liftedPlans` in `lean/Dsig/ConcreteSecurity/WhirLift.lean`.
//!
//! Searches wider initial rates (`rate 1/2..1/16` for `n <= 21`, `1/2..1/4` for `n >= 22`),
//! adaptive per-round domain shrinkage (`log_domains`), fold plans (up to six rounds, folds
//! `1..=7`, final variables `2..=8`), and proof-of-work grinding (default `DEFAULT_GRIND_BITS = 16`)
//! under each proven regime ([`Regime::is_proven`]), keeping `JohnsonLinear` all the way through
//! `n = 30` without any `UniqueDecoding` cliff. Output is Rust source on stdout.

use dsig_whir::schedule::{
    Config, DEFAULT_FOLD, DEFAULT_GRIND_BITS, DEFAULT_TARGET_BITS, PairSchedule, Regime, Schedule,
};

/// Proof-of-work bits of every row (third argument, defaults to 16).
static GRIND: std::sync::OnceLock<usize> = std::sync::OnceLock::new();

fn grind() -> usize {
    *GRIND.get().expect("set in main")
}

/// Compositions of `total` into at most `parts` parts, each in `k_min..=7`.
fn compositions(total: usize, parts: usize, k_min: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if total == 0 {
        if !cur.is_empty() {
            out.push(cur.clone());
        }
        return;
    }
    if cur.len() == parts || total < k_min {
        return;
    }
    for k in k_min..=7.min(total) {
        cur.push(k);
        compositions(total - k, parts, k_min, cur, out);
        cur.pop();
    }
}

fn plans_for(vars: usize, first_min: usize, k_min: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for fin in 2..=8usize {
        if vars <= fin {
            continue;
        }
        compositions(vars - fin, 6, k_min, &mut Vec::new(), &mut out);
    }
    out.retain(|p| p[0] >= first_min);
    out
}

fn regime_name(r: Regime) -> &'static str {
    match r {
        Regime::UniqueDecoding => "UniqueDecoding",
        Regime::Johnson => "Johnson",
        Regime::JohnsonLinear => "JohnsonLinear",
        Regime::ChaiFan => "ChaiFan",
    }
}

fn fmt(v: &[usize]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
}

struct Row {
    single: Option<String>,
    pair: Option<String>,
    note: String,
}

fn row(n: usize, zk: bool) -> Row {
    let regimes = [Regime::JohnsonLinear, Regime::UniqueDecoding, Regime::Johnson];
    let old = [Regime::UniqueDecoding, Regime::Johnson].into_iter().filter_map(|regime| {
        Schedule::new(Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk }).ok()
    });
    let Some(base) = old.min_by_key(|s| s.proof_bytes_max) else {
        return Row { single: None, pair: None, note: format!("// n = {n}, zk = {zk}: no fixed-fold schedule; no plan") };
    };
    let d0_min = base.rounds[0].log_domain;
    let vars = base.vars;
    // Allow wider initial rates (1/4..1/16 for n <= 21; 1/2..1/4 for n >= 22 to cap prover RAM).
    let max_extra = if n <= 21 { 4 } else { 2 };
    let d0_hi = (n + max_extra).max(d0_min).min(dsig_field::fp::TWO_ADICITY);
    let caps: &[Option<usize>] = &[None, Some(9), Some(7), Some(5), Some(4), Some(3)];

    let mut best: Option<Schedule> = None;
    let k_min = if n >= 16 { 2 } else { 1 };
    let cands = plans_for(vars, if n >= 16 { 3 } else { 1 }, k_min);
    for regime in regimes {
        if regime == Regime::Johnson && n >= 16 {
            continue;
        }
        if regime == Regime::UniqueDecoding && n >= 14 && best.is_some() {
            continue;
        }
        let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk };
        for d0 in d0_min..=d0_hi {
            for p in &cands {
                for &cap in caps {
                    let lds = Schedule::adaptive_domains(n, d0, p, cap);
                    if let Ok(s) = Schedule::from_plan_with_domains(cfg, lds, p.clone(), grind()) {
                        if best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                            best = Some(s);
                        }
                    }
                }
            }
        }
    }
    let Some(best) = best else {
        return Row { single: None, pair: None, note: format!("// n = {n}, zk = {zk}: no feasible plan") };
    };
    let d0_best = best.rounds[0].log_domain;
    let lds: Vec<usize> = best.rounds.iter().map(|r| r.log_domain).collect();
    let folds: Vec<usize> = best.rounds.iter().map(|r| r.fold_vars).collect();
    let single = format!(
        "    Plan {{ num_vars: {n}, zk: {zk}, regime: Regime::{}, log_domain0: {d0_best}, log_domains: &[{}], folds: &[{}], grind_bits: {} }},",
        regime_name(best.config.regime),
        fmt(&lds),
        fmt(&folds),
        grind()
    );
    let note = format!(
        "// n = {n}, zk = {zk}: {} -> {} bytes (bound), {} (d0={d0_best}, rate=1/{}, min_pq={:.2})",
        base.proof_bytes_max,
        best.proof_bytes_max,
        regime_name(best.config.regime),
        1usize << (d0_best - n),
        best.rounds.iter().map(|r| r.per_query_bits).fold(f64::INFINITY, f64::min),
    );
    let mut pair = None;
    if zk {
        let mut bp: Option<PairSchedule> = None;
        for regime in regimes {
            if regime == Regime::Johnson && n >= 16 {
                continue;
            }
            if regime == Regime::UniqueDecoding && n >= 14 && bp.is_some() {
                continue;
            }
            let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk };
            for k0 in (if n >= 16 { 3 } else { 2 })..=7usize {
                if k0 >= vars {
                    continue;
                }
                let g_vars = vars - k0 + 1;
                for g in plans_for(g_vars, k_min, k_min) {
                    for g_drop in 1..=k0.min(4) {
                        if d0_best <= g_drop {
                            continue;
                        }
                        let g_d0 = d0_best - g_drop;
                        for &cap in caps {
                            let g_lds = Schedule::adaptive_domains(g_vars, g_d0, &g, cap);
                            if let Ok(s) = PairSchedule::with_domains_grinding(cfg, d0_best, k0, g_lds, g.clone(), grind()) {
                                if s.single.rounds[0].log_domain == d0_best
                                    && bp.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max)
                                {
                                    bp = Some(s);
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(s) = bp {
            let g_lds: Vec<usize> = s.g_rounds.iter().map(|r| r.log_domain).collect();
            let g: Vec<usize> = s.g_rounds.iter().map(|r| r.fold_vars).collect();
            pair = Some(format!(
                "    PairPlan {{ num_vars: {n}, regime: Regime::{}, log_domain0: {d0_best}, k0: {}, g_log_domains: &[{}], g_folds: &[{}], grind_bits: {} }}, // {} bytes (bound), two singles {}",
                regime_name(s.config.regime),
                s.single.rounds[0].fold_vars,
                fmt(&g_lds),
                fmt(&g),
                grind(),
                s.proof_bytes_max,
                2 * best.proof_bytes_max
            ));
        }
    }
    Row { single: Some(single), pair, note }
}

/// The lifted plans of `lo..=hi` variables: 8 rows, first fold 2, the widest initial rate of
/// [`LiftParams::shipped_log_inv_rate`]. A size without a plan is a comment.
fn lift_table(lo: usize, hi: usize) {
    use dsig_whir::lift::{DEFAULT_FIRST_FOLD, DEFAULT_LOG_ROWS, LiftParams};
    let rows: Vec<Result<LiftParams, String>> = std::thread::scope(|sc| {
        let hs: Vec<_> = (lo..=hi)
            .map(|n| {
                sc.spawn(move || {
                    LiftParams::optimized(
                        n,
                        DEFAULT_LOG_ROWS,
                        DEFAULT_FIRST_FOLD,
                        LiftParams::shipped_log_inv_rate(n),
                        DEFAULT_TARGET_BITS,
                        DEFAULT_GRIND_BITS,
                    )
                    .map_err(|e| format!("// n = {n}: no lifted plan ({e:?})"))
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().expect("row")).collect()
    });
    println!("pub const LIFT_PLANS: &[LiftPlan] = &[");
    for r in &rows {
        match r {
            Err(note) => println!("    {note}"),
            Ok(p) => {
                let s = &p.schedule;
                let lds: Vec<usize> = s.rounds.iter().map(|r| r.log_domain).collect();
                let folds: Vec<usize> = s.rounds.iter().map(|r| r.fold_vars).collect();
                println!(
                    "    LiftPlan {{ num_vars: {}, log_rows: {}, regime: Regime::{}, log_domains: &[{}], folds: &[{}], grind_bits: {} }}, // {} bytes (bound, one claim), rows at rate 1/{}",
                    p.num_vars,
                    p.log_rows,
                    regime_name(s.config.regime),
                    fmt(&lds),
                    fmt(&folds),
                    s.rounds[0].grind_bits,
                    p.proof_bytes_bound(1),
                    1usize << (lds[0] - s.config.num_vars),
                );
            }
        }
    }
    println!("];");
    println!("-- liftedPlans");
    for p in rows.iter().flatten() {
        println!("   {},", p.lean_row());
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "lift") {
        let n: Vec<usize> = args[1..].iter().map(|x| x.parse().expect("sizes")).collect();
        match n.as_slice() {
            [] => lift_table(10, 30),
            [l, h] => lift_table(*l, *h),
            _ => panic!("usage: plan_table lift [n_min n_max]"),
        }
        return;
    }
    let a: Vec<usize> = args.iter().map(|x| x.parse().expect("sizes")).collect();
    let (lo, hi, g) = match a.as_slice() {
        [] => (1, 30, DEFAULT_GRIND_BITS),
        [l, h] => (*l, *h, DEFAULT_GRIND_BITS),
        [l, h, g] => (*l, *h, *g),
        _ => panic!("usage: plan_table [n_min n_max [grind_bits]]"),
    };
    GRIND.set(g).expect("once");
    assert!(lo <= hi, "empty range {lo}..={hi}: the table would be empty");
    let jobs: Vec<(usize, bool)> = (lo..=hi).flat_map(|n| [(n, false), (n, true)]).collect();
    let rows: Vec<Row> = std::thread::scope(|sc| {
        let hs: Vec<_> = jobs.iter().map(|&(n, zk)| sc.spawn(move || row(n, zk))).collect();
        hs.into_iter().map(|h| h.join().expect("row")).collect()
    });
    println!("// Generated by `cargo run --release -p dsig-whir --example plan_table`; see that file.");
    for r in &rows {
        println!("{}", r.note);
    }
    println!("pub const PLANS: &[Plan] = &[");
    for r in rows.iter().filter_map(|r| r.single.as_ref()) {
        println!("{r}");
    }
    println!("];");
    println!("pub const PAIR_PLANS: &[PairPlan] = &[");
    for r in rows.iter().filter_map(|r| r.pair.as_ref()) {
        println!("{r}");
    }
    println!("];");
}

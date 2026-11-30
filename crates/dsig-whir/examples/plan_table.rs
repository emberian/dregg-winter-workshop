//! `plan_table [n_min n_max [grind_bits]]`: generates `crates/dsig-whir/src/plans.rs`.
//!
//! For every `num_vars` in the range and both zero-knowledge settings it keeps the initial
//! domain of the previous fixed-fold schedule (the cheaper of unique decoding and Johnson at fold 4), so the
//! prover's codeword does not grow, and searches every fold plan (up to six rounds, folds
//! `1..=7`, final variables `2..=8`) under each proven regime for the smallest
//! `proof_bytes_max`. For zero knowledge it also searches the shared-rounds pair
//! ([`dsig_whir::schedule::PairSchedule`]) at the same domain. Every candidate, the previous
//! schedule's plan included, is built with `grind_bits` of proof of work on each query challenge
//! (default 0). Output is Rust source on stdout.

use dsig_whir::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS, PairSchedule, Regime, Schedule};

/// Proof-of-work bits of every row (third argument).
static GRIND: std::sync::OnceLock<usize> = std::sync::OnceLock::new();

fn grind() -> usize {
    *GRIND.get().expect("set in main")
}

/// Compositions of `total` into at most `parts` parts, each in `1..=7`.
fn compositions(total: usize, parts: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if total == 0 {
        if !cur.is_empty() {
            out.push(cur.clone());
        }
        return;
    }
    if cur.len() == parts {
        return;
    }
    for k in 1..=7.min(total) {
        cur.push(k);
        compositions(total - k, parts, cur, out);
        cur.pop();
    }
}

fn plans_for(vars: usize, first_min: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for fin in 2..=8usize {
        if vars <= fin {
            continue;
        }
        compositions(vars - fin, 6, &mut Vec::new(), &mut out);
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
    // The machine-checked or refereed regimes (`Regime::is_proven`); Chai-Fan is never cheaper.
    let regimes = [Regime::UniqueDecoding, Regime::Johnson, Regime::JohnsonLinear].into_iter();
    // The schedule `WhirParams::new` shipped before this table: the cheaper of unique decoding and
    // Johnson (BCIKS20) at fold 4.
    let old = [Regime::UniqueDecoding, Regime::Johnson].into_iter().filter_map(|regime| {
        Schedule::new(Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk }).ok()
    });
    let Some(base) = old.min_by_key(|s| s.proof_bytes_max) else {
        return Row { single: None, pair: None, note: format!("// n = {n}, zk = {zk}: no fixed-fold schedule; no plan") };
    };
    let d0 = base.rounds[0].log_domain;
    let vars = base.vars;
    // The previous schedule's plan is always a candidate, even when it has more rounds than the
    // search, rebuilt with the row's grinding.
    let base_folds: Vec<usize> = base.rounds.iter().map(|r| r.fold_vars).collect();
    let Ok(base) = Schedule::from_plan_grinding(base.config, d0, base_folds, grind()) else {
        return Row { single: None, pair: None, note: format!("// n = {n}, zk = {zk}: the previous plan fails with grinding; no plan") };
    };
    let mut best: Option<Schedule> = Some(base.clone());
    for regime in regimes.clone() {
        let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk };
        for p in plans_for(vars, 1) {
            if let Ok(s) = Schedule::from_plan_grinding(cfg, d0, p, grind()) {
                if s.rounds[0].log_domain == d0 && best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                    best = Some(s);
                }
            }
        }
    }
    let best = best.expect("the previous schedule is a candidate");
    let folds: Vec<usize> = best.rounds.iter().map(|r| r.fold_vars).collect();
    let single = format!(
        "    Plan {{ num_vars: {n}, zk: {zk}, regime: Regime::{}, log_domain0: {d0}, folds: &[{}], grind_bits: {} }},",
        regime_name(best.config.regime),
        fmt(&folds),
        grind()
    );
    let note = format!(
        "// n = {n}, zk = {zk}: {} -> {} bytes (bound), {}",
        base.proof_bytes_max,
        best.proof_bytes_max,
        regime_name(best.config.regime)
    );
    let mut pair = None;
    if zk {
        let mut bp: Option<PairSchedule> = None;
        for regime in regimes {
            let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk };
            for k0 in 1..=7usize {
                if k0 >= vars {
                    continue;
                }
                for g in plans_for(vars - k0 + 1, 1) {
                    if let Ok(s) = PairSchedule::with_grinding(cfg, d0, k0, g, grind()) {
                        if s.single.rounds[0].log_domain == d0 && bp.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                            bp = Some(s);
                        }
                    }
                }
            }
        }
        if let Some(s) = bp {
            let g: Vec<usize> = s.g_rounds.iter().map(|r| r.fold_vars).collect();
            pair = Some(format!(
                "    PairPlan {{ num_vars: {n}, regime: Regime::{}, log_domain0: {d0}, k0: {}, g_folds: &[{}], grind_bits: {} }}, // {} bytes (bound), two singles {}",
                regime_name(s.config.regime),
                s.single.rounds[0].fold_vars,
                fmt(&g),
                grind(),
                s.proof_bytes_max,
                2 * best.proof_bytes_max
            ));
        }
    }
    Row { single: Some(single), pair, note }
}

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().expect("sizes")).collect();
    let (lo, hi, g) = match a.as_slice() {
        [] => (1, 30, 0),
        [l, h] => (*l, *h, 0),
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

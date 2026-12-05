//! `size_breakdown [n ...]`: where the bytes of one WHIR opening go, from the calculator alone
//! (no proving). Every row is `Schedule::proof_bytes_bound` split by what the bytes carry:
//! round-0 base-field fiber values, round-0 zero-knowledge mask values and salts, extension
//! fiber values of later rounds, Merkle siblings (worst case), and the rest (sumcheck
//! polynomials, roots, out-of-domain answers, final polynomial, length prefixes).
//!
//! It is the same arithmetic as `proof_bytes_bound`; `main` asserts the parts sum to it.

use dsig_whir::schedule::{
    Config, DEFAULT_FOLD, DIGEST_BYTES, EXT_BYTES, Regime, SALT_BYTES, Schedule, max_siblings,
};

#[derive(Default)]
struct Parts {
    base_values: usize,
    zk_mask_salt: usize,
    ext_values: usize,
    siblings: usize,
    rest: usize,
}

impl Parts {
    fn total(&self) -> usize {
        self.base_values + self.zk_mask_salt + self.ext_values + self.siblings + self.rest
    }
}

fn parts(s: &Schedule) -> Parts {
    let zk = s.config.zk;
    let mut p = Parts { rest: 8 + EXT_BYTES * s.ood0, ..Parts::default() };
    let last = s.rounds.len() - 1;
    for (i, r) in s.rounds.iter().enumerate() {
        let q = r.queries.min(r.fibers());
        let leaf = 1usize << r.fold_vars;
        p.rest += 4 + 2 * EXT_BYTES * r.fold_vars;
        p.rest += 1 + if zk && i == 0 { EXT_BYTES } else { 0 };
        p.rest += 1 + if i < last { DIGEST_BYTES } else { 0 };
        p.rest += 4 + EXT_BYTES * r.ood_next;
        p.rest += 16;
        if i == 0 {
            p.base_values += 8 * leaf * q;
            if zk {
                p.zk_mask_salt += (EXT_BYTES + SALT_BYTES) * q;
            }
        } else {
            p.ext_values += EXT_BYTES * leaf * q;
        }
        p.siblings += DIGEST_BYTES * max_siblings(q, r.log_domain - r.fold_vars);
    }
    p.rest += 4 + EXT_BYTES * s.final_dim;
    p
}

fn row(tag: &str, s: &Schedule) {
    let p = parts(s);
    assert_eq!(p.total(), s.proof_bytes_bound(), "parts must sum to proof_bytes_bound");
    let kib = |x: usize| x as f64 / 1024.0;
    let q: Vec<String> = s.rounds.iter().map(|r| r.queries.to_string()).collect();
    let f: Vec<String> = s.rounds.iter().map(|r| r.fold_vars.to_string()).collect();
    println!(
        "{tag:<44} folds {:<12} q {:<24} | total {:>7.1} | base {:>6.1} zk {:>5.1} ext {:>6.1} merkle {:>6.1} rest {:>5.1} KiB | merkle {:>4.1}%",
        f.join(","),
        q.join(","),
        kib(p.total()),
        kib(p.base_values),
        kib(p.zk_mask_salt),
        kib(p.ext_values),
        kib(p.siblings),
        kib(p.rest),
        100.0 * p.siblings as f64 / p.total() as f64,
    );
}

/// The smallest proof-size bound over fold plans (up to 6 rounds, folds 2..=7) at the initial
/// domain `2^(num_vars + 1)`, the domain `cheapest_proven` uses, so the prover's codeword does
/// not grow.
fn best_at_shipped_domain(n: usize, regime: Regime, target: f64) -> Option<Schedule> {
    fn go(cfg: Config, d0: usize, cur: &mut Vec<usize>, best: &mut Option<Schedule>) {
        let used: usize = cur.iter().sum();
        if !cur.is_empty() {
            if let Ok(s) = Schedule::from_plan(cfg, d0, cur.clone()) {
                if best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                    *best = Some(s);
                }
            }
        }
        if cur.len() >= 6 || used + 2 > cfg.num_vars {
            return;
        }
        for kv in 2..=7 {
            cur.push(kv);
            go(cfg, d0, cur, best);
            cur.pop();
        }
    }
    let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: target, zk: true };
    let mut best = None;
    go(cfg, n + 1, &mut Vec::new(), &mut best);
    best
}

fn main() {
    let sizes: Vec<usize> =
        std::env::args().skip(1).map(|a| a.parse().unwrap_or_else(|_| panic!("not a size: {a}"))).collect();
    let sizes = if sizes.is_empty() { vec![20, 22, 25] } else { sizes };
    for n in sizes {
        println!("== num_vars {n}, zk ==");
        let shipped = Schedule::cheapest_proven(n, DEFAULT_FOLD, 128.0, true).expect("shipped schedule");
        row("shipped: cheapest_proven, QROM128", &shipped);
        for (target, tname) in [(128.0, "QROM128"), (100.0, "QROM100")] {
            for regime in [Regime::UniqueDecoding, Regime::JohnsonLinear] {
                let label = format!("{} opt {tname}", if regime == Regime::UniqueDecoding { "UD" } else { "JohnsonLinear" });
                match Schedule::optimized(n, regime, target, true) {
                    Ok(s) => row(&label, &s),
                    Err(e) => println!("{label:<44} {e:?}"),
                }
            }
        }
        for regime in [Regime::UniqueDecoding, Regime::JohnsonLinear] {
            let label = format!("{} best at shipped domain, QROM128", if regime == Regime::UniqueDecoding { "UD" } else { "JohnsonLinear" });
            match best_at_shipped_domain(n, regime, 128.0) {
                Some(s) => row(&label, &s),
                None => println!("{label:<44} infeasible"),
            }
        }
        let fixed = Schedule::new(Config { num_vars: n, fold: DEFAULT_FOLD, regime: Regime::JohnsonLinear, target_bits: 128.0, zk: true });
        if let Ok(s) = fixed {
            row("JohnsonLinear fixed fold 4, QROM128", &s);
        }
    }
}

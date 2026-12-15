//! `evm_plan_search [num_vars] [--zk]`: the schedule search behind `dsig_whir::evm::EVM_PLANS`.
//!
//! For every [`EvmTier`] it builds every plan the calculator accepts (folds `1..=8`, at most six
//! rounds, final variables `2..=8`, initial rates `2^-1..2^-9`, the adaptive domain caps of
//! [`Schedule::adaptive_domains`]) and ranks them by an estimate of the Ethereum L1 cost of the
//! Lean-emitted `WhirKeccakVerifier` on them: `16` gas per calldata byte of the
//! [`dsig_whir::evm::encode_calldata`] layout, plus per-operation execution costs measured on the
//! verifier's own `debug_traceCall` profile (an `Ext5` product with its operand copies, a Merkle
//! node hash, a round-0 DIF butterfly, a base-point power-sum step, ...). The estimate ranks plans;
//! the gas the contract spends is what Foundry measures.

use dsig_whir::evm::EvmTier;
use dsig_whir::schedule::{Config, DEFAULT_FOLD, Schedule, max_siblings};

/// `(calldata bytes, distinct-query bound, sibling bound)` of one opening at one claim.
fn evm_bytes(s: &Schedule) -> (usize, usize, usize) {
    let zk = s.config.zk;
    let mut b = 36 + 40 * (s.config.num_vars + 1) + 40 * s.ood0 + if zk { 32 + 40 } else { 0 };
    let last = s.rounds.len() - 1;
    let mut qs = 0;
    let mut sib = 0;
    for (i, r) in s.rounds.iter().enumerate() {
        let q = r.queries.min(r.fibers());
        qs += q;
        let leaf = 1usize << r.fold_vars;
        b += 80 * r.fold_vars + 4 + if r.grind_bits > 0 { 8 } else { 0 };
        if i < last {
            b += 32 + 40 * r.ood_next;
        }
        b += q * leaf * if i == 0 { 8 } else { 40 };
        if i == 0 && zk {
            b += q * (32 + 40);
        }
        let ms = max_siblings(q, r.log_domain - r.fold_vars);
        sib += ms;
        b += 32 * ms;
    }
    b += 40 * s.final_dim;
    (b, qs, sib)
}

/// The L1 gas estimate (calldata plus execution).
fn gas(s: &Schedule) -> f64 {
    let (b, _, sib) = evm_bytes(s);
    let em = 700.0; // one Ext5 product with its operand copies
    let fd = (1usize << s.final_vars) as f64;
    let mut g = 16.0 * b as f64 + 290.0 * sib as f64 + 30000.0;
    let last = s.rounds.len() - 1;
    let m = s.vars;
    let head0 = (m - s.final_vars) as f64;
    // claim (multilinear tail) and the round-0 out-of-domain terms (Ext points)
    g += head0 * (2.0 * em + 300.0) + (fd - 1.0) * 900.0 + 2.0 * em;
    g += s.ood0 as f64 * (head0 * (3.0 * em + 300.0) + fd * 900.0 + 2.0 * em + 2.0 * em);
    let mut offset = 0;
    for (i, r) in s.rounds.iter().enumerate() {
        let q = r.queries.min(r.fibers()) as f64;
        let k = r.fold_vars as f64;
        let w = (1usize << r.fold_vars) as f64;
        g += k * 1700.0; // sumcheck steps
        let fold = if i == 0 {
            65.0 * k * w / 2.0 + 52.0 * w / 2.0 + 170.0 * w + 63.0 * w
        } else {
            (w - 1.0) * (830.0 + em) + 63.0 * 5.0 * w
        };
        let setup = if i == 0 { (w - 1.0) * em + 120.0 * w } else { 0.0 } + 8000.0;
        g += setup + q * (fold + 120.0 + 8.0 * w * if i == 0 { 1.0 } else { 5.0 } / 32.0 * 6.0 + 2700.0);
        offset += r.fold_vars;
        if i < last {
            let head = (m - offset - s.final_vars) as f64;
            g += q * (head * (em + 400.0) + 155.0 * fd + 2.0 * em + 2.0 * em);
            g += r.ood_next as f64 * (head * (3.0 * em + 300.0) + fd * 900.0 + 4.0 * em);
        } else {
            g += q * 155.0 * fd;
        }
    }
    g
}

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
    for k in 1..=8.min(total) {
        cur.push(k);
        compositions(total - k, parts, cur, out);
        cur.pop();
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args.get(1).map(|a| a.parse().expect("num_vars")).unwrap_or(16);
    let zk = args.iter().any(|a| a == "--zk");
    for tier in EvmTier::ALL {
        let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime: tier.regime(), target_bits: tier.config_target_bits(), zk };
        let mut plans = Vec::new();
        for fin in 2..=8usize {
            compositions(n + zk as usize - fin, 6, &mut Vec::new(), &mut plans);
        }
        let mut best: Vec<(f64, Schedule)> = Vec::new();
        for folds in plans {
            for d0 in n + 1..=n + 9 {
                for cap in [None, Some(9), Some(7), Some(6), Some(5), Some(4), Some(3), Some(2)] {
                    let lds = Schedule::adaptive_domains(n, d0, &folds, cap);
                    if let Ok(s) = Schedule::from_plan_with_domains(cfg, lds, folds.clone(), tier.grind_bits()) {
                        best.push((gas(&s), s));
                    }
                }
            }
        }
        best.sort_by(|a, b| a.0.total_cmp(&b.0));
        best.dedup_by(|a, b| a.1 == b.1);
        println!("== {} n={n} zk={zk} target_bits={:.3}", tier.name(), cfg.target_bits);
        for (g, s) in best.iter().take(6) {
            let (b, qs, sib) = evm_bytes(s);
            let lds: Vec<usize> = s.rounds.iter().map(|r| r.log_domain).collect();
            let folds: Vec<usize> = s.rounds.iter().map(|r| r.fold_vars).collect();
            let q: Vec<usize> = s.rounds.iter().map(|r| r.queries).collect();
            let ood: Vec<usize> = s.rounds.iter().map(|r| r.ood_next).collect();
            println!(
                "gas~{:.0} bytes={b} queries<={qs} sib<={sib} rbr={:.2} lds={lds:?} folds={folds:?} q={q:?} ood0={} ood={ood:?} fv={} fdim={} blind={}",
                g, s.rbr_bits, s.ood0, s.final_vars, s.final_dim, s.blind_cells
            );
        }
    }
}

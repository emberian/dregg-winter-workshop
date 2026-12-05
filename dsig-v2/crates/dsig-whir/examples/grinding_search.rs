//! `grinding_search [n ...]`: the joint search over initial domain, fold plan and regime with
//! proof-of-work grinding, against the same search without it, for hiding openings.
//!
//! For `tau` in `{0, 20, 24}` and each proven regime, every initial domain from the shipped one
//! up to `2^(num_vars + 6)` (rate down to about `2^-5`, so zero-knowledge rate `2^-3` is
//! reachable) and every fold plan of up to six rounds (folds `1..=7`, final variables `2..=8`)
//! is built with [`Schedule::from_plan_grinding`]; the smallest `proof_bytes_max` per
//! `(tau, initial domain)` is printed with its rate, `eta`, bits per query, blinding cells, the
//! codeword's size and the proof-of-work hashes. Then the shipped pair plan at `tau`, and the
//! wall time of `open` on the shipped plan of `2^16` variables at each `tau` (the difference is
//! the nonce search).
use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_whir::pair::PairParams;
use dsig_whir::plans::{pair_plan, plan};
use dsig_whir::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS, PairSchedule, Regime, Schedule};
use dsig_whir::{WhirParams, commit, open};
use std::time::Instant;

const TAUS: [usize; 3] = [0, 20, 24];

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

/// Fold plans for `vars` committed variables (the zero-knowledge count can be one more when the
/// blinding spills; both are tried).
fn plans(vars: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for v in [vars, vars + 1] {
        for fin in 2..=8usize {
            if v > fin {
                compositions(v - fin, 6, &mut Vec::new(), &mut out);
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

fn cfg(n: usize, regime: Regime) -> Config {
    Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk: true }
}

fn search(n: usize, tau: usize, d0: usize, candidates: &[Vec<usize>]) -> Option<Schedule> {
    let mut best: Option<Schedule> = None;
    for regime in [Regime::UniqueDecoding, Regime::Johnson, Regime::JohnsonLinear] {
        for p in candidates {
            if let Ok(s) = Schedule::from_plan_grinding(cfg(n, regime), d0, p.clone(), tau) {
                if s.rounds[0].log_domain == d0 && best.as_ref().is_none_or(|b| s.proof_bytes_max < b.proof_bytes_max) {
                    best = Some(s);
                }
            }
        }
    }
    best
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("n")).collect();
    let sizes = if args.is_empty() { vec![18, 22, 25] } else { args };
    for &n in &sizes {
        let shipped = plan(n, true).expect("shipped plan");
        let shipped_bytes = Schedule::shipped(n, true).unwrap().proof_bytes_max;
        println!("== num_vars {n}, zero knowledge; shipped plan {:?} at 2^{}: {shipped_bytes} bytes ==", shipped.folds, shipped.log_domain0);
        let candidates = plans(n + 1);
        let jobs: Vec<(usize, usize)> =
            TAUS.iter().flat_map(|&t| (shipped.log_domain0..=(n + 6).min(dsig_field::fp::TWO_ADICITY)).map(move |d| (t, d))).collect();
        let rows: Vec<(usize, usize, Option<Schedule>)> = std::thread::scope(|sc| {
            let hs: Vec<_> = jobs.iter().map(|&(t, d)| sc.spawn({ let c = &candidates; move || (t, d, search(n, t, d, c)) })).collect();
            hs.into_iter().map(|h| h.join().expect("search")).collect()
        });
        for (tau, d0, best) in rows {
            match best {
                Some(s) => {
                    let r0 = &s.rounds[0];
                    let folds: Vec<usize> = s.rounds.iter().map(|r| r.fold_vars).collect();
                    let q: Vec<usize> = s.rounds.iter().map(|r| r.queries).collect();
                    println!(
                        "tau {tau:2} d0 {d0}: {} bytes ({:.3} of shipped) {:?} folds {folds:?} queries {q:?} rate0 {:.4} eta0 {:.4} bits/query0 {:.3} blind {} codeword {} MiB pow 2^{:.1} hashes",
                        s.proof_bytes_max,
                        s.proof_bytes_max as f64 / shipped_bytes as f64,
                        s.config.regime,
                        r0.rate,
                        r0.eta,
                        r0.per_query_bits,
                        s.blind_cells,
                        (8usize << d0) >> 20,
                        if tau == 0 { 0.0 } else { tau as f64 + (s.rounds.len() as f64).log2() }
                    );
                }
                None => println!("tau {tau:2} d0 {d0}: no feasible plan"),
            }
        }
        if let Some(pp) = pair_plan(n) {
            let base = PairParams::shipped(n).unwrap().schedule.proof_bytes_max;
            for tau in TAUS {
                let s = PairSchedule::with_grinding(cfg(n, pp.regime), pp.log_domain0, pp.k0, pp.g_folds.to_vec(), tau).unwrap();
                println!("pair shipped plan tau {tau:2}: {} bytes ({:.3})", s.proof_bytes_max, s.proof_bytes_max as f64 / base as f64);
            }
        }
    }
    // Prover time: the shipped hiding plan of 2^16 variables at each tau.
    let n = 16;
    let p = plan(n, true).unwrap();
    let mut rng = XofRng::from_seed([5; 32]);
    let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
    let z: Vec<_> = (0..n).map(|_| rng.ext5()).collect();
    let v = dsig_field::poly::mle_eval_base(&evals, &z);
    for tau in TAUS {
        let params = WhirParams::with_plan_grinding(cfg(n, p.regime), p.log_domain0, p.folds.to_vec(), tau).unwrap();
        let (_, st) = commit(&params, &evals, &mut rng);
        let t0 = Instant::now();
        let proof = open(&params, st, &[(z.clone(), v)], &mut dsig_field::Transcript::new(b"time")).unwrap();
        println!(
            "open 2^{n} tau {tau:2}: {:.3} s, {} rounds, {} bytes",
            t0.elapsed().as_secs_f64(),
            params.schedule.rounds.len(),
            proof.to_bytes().len()
        );
    }
}

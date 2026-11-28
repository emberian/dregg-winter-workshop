//! `whir_bench [schedules] [n ...]`: commit/open/verify timings and the calculator numbers.
//! With `schedules`, prints every regime's schedule without running the protocol.

use std::time::Instant;

use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS, Regime, Schedule};
use dsig_whir::{WhirParams, commit_os, open, verify};

fn describe(s: &Schedule) -> String {
    let queries: Vec<String> = s.rounds.iter().map(|r| r.queries.to_string()).collect();
    let folds: Vec<String> = s.rounds.iter().map(|r| r.fold_vars.to_string()).collect();
    let per_round: Vec<String> = s
        .rounds
        .iter()
        .enumerate()
        .map(|(i, _)| {
            let b = s.terms.iter().filter(|t| t.round == i).map(|t| t.bits).fold(f64::INFINITY, f64::min);
            format!("{b:.2}")
        })
        .collect();
    let w = s.weakest();
    format!(
        "{} | folds {} | rate0 {:.4} | queries {} | ood0 {} | rbr/round [{}] (need {:.2}, weakest {:.2} {:?}@{}) | QROM {:.2} | classical {:.2} | blind {} ({:.3}%) | proof <= {:.1} KiB",
        s.config.regime.label(),
        folds.join(","),
        s.rounds[0].rate,
        queries.join(","),
        s.ood0,
        per_round.join(", "),
        s.required_rbr_bits,
        w.bits,
        w.kind,
        w.round,
        s.qrom_bits,
        s.classical_bits,
        s.blind_cells,
        100.0 * s.blind_overhead(),
        s.proof_bytes_max as f64 / 1024.0
    )
}

fn schedules(sizes: &[usize]) {
    for &n in sizes {
        for zk in [false, true] {
            for regime in Regime::ALL {
                let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk };
                match Schedule::new(cfg) {
                    Ok(s) => println!("n={n} zk={zk} [fixed] {}", describe(&s)),
                    Err(e) => println!("n={n} zk={zk} [fixed] {}: {e:?}", regime.label()),
                }
                if let Ok(opt) = Schedule::optimized(n, regime, DEFAULT_TARGET_BITS, zk) {
                    println!("n={n} zk={zk} [opt]   {}", describe(&opt));
                }
            }
        }
    }
}

fn run_with(label: &str, params: WhirParams) {
    let n = params.num_vars();
    let zk = params.zk();
    let mut rng = XofRng::from_seed([n as u8; 32]);
    let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
    let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
    let claims = vec![(z.clone(), mle_eval_base(&evals, &z))];
    let t0 = Instant::now();
    let (commitment, state) = commit_os(&params, &evals).expect("OS entropy");
    let t_commit = t0.elapsed();
    let mut tp = Transcript::new(b"bench");
    let t1 = Instant::now();
    let proof = open(&params, state, &claims, &mut tp).expect("open");
    let t_open = t1.elapsed();
    let bytes = proof.to_bytes();
    let mut tv = Transcript::new(b"bench");
    let t2 = Instant::now();
    verify(&params, &commitment, &claims, &proof, &mut tv).expect("verify");
    let t_verify = t2.elapsed();
    let s = &params.schedule;
    println!(
        "{label} n={n} zk={zk} commit {:.1} ms | open {:.1} ms | verify {:.2} ms | proof {:.1} KiB | {}{}",
        t_commit.as_secs_f64() * 1e3,
        t_open.as_secs_f64() * 1e3,
        t_verify.as_secs_f64() * 1e3,
        bytes.len() as f64 / 1024.0,
        describe(s),
        if zk { format!(" | leaf-data overhead {:.2}%", 100.0 * s.leaf_overhead()) } else { String::new() }
    );
}

fn run(n: usize, zk: bool) {
    run_with("[default-UD]", WhirParams::new(n, zk).expect("schedule"));
    if let Ok(p) = WhirParams::optimized(n, Regime::JohnsonLinear, zk) {
        run_with("[opt-JL]    ", p);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let only_schedules = args.first().is_some_and(|a| a == "schedules");
    let sizes: Vec<usize> = args.iter().filter_map(|a| a.parse().ok()).collect();
    let sizes = if sizes.is_empty() { vec![16, 20, 22, 24] } else { sizes };
    if only_schedules {
        schedules(&sizes);
        return;
    }
    for &n in &sizes {
        for zk in [false, true] {
            run(n, zk);
        }
    }
}

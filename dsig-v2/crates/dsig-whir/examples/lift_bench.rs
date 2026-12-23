//! `lift_bench [--reps R] [--only PHASE] [n ...]`: one commitment and one opening of a `2^n`
//! table at one point, as a plain WHIR opening (the shipped plan of `n`, without blinding) and as
//! a lifted opening ([`dsig_whir::lift`], 8 rows, first fold 2).
//!
//! For every size it prints the two plans and, per phase, the least and the median wall time of
//! `R` runs (default 5), the proof bytes and the commitment bytes. Threads follow `DSIG_THREADS`.
//!
//! `--only PHASE` runs one phase once and prints nothing but its wall time, for counting its
//! instructions from outside (`perf stat`): `plain-commit`, `plain-open` (commit, then open),
//! `lift-commit`, `lift-open` (commit, then open). An opening's own count is the difference.

use std::time::Instant;

use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::lift::{self, LiftParams};
use dsig_whir::schedule::Schedule;
use dsig_whir::{WhirParams, commit, verify};

fn timed<R>(reps: usize, mut f: impl FnMut() -> R) -> (f64, f64, R) {
    let mut times = Vec::with_capacity(reps);
    let mut last = None;
    for _ in 0..reps {
        let t0 = Instant::now();
        let out = f();
        times.push(t0.elapsed().as_secs_f64() * 1e3);
        last = Some(out);
    }
    times.sort_by(f64::total_cmp);
    (times[0], times[times.len() / 2], last.expect("at least one run"))
}

fn plan(s: &Schedule) -> String {
    let folds: Vec<String> = s.rounds.iter().map(|r| r.fold_vars.to_string()).collect();
    let domains: Vec<String> = s.rounds.iter().map(|r| r.log_domain.to_string()).collect();
    let queries: Vec<String> = s.rounds.iter().map(|r| r.queries.to_string()).collect();
    // The rounds as `Dsig.ConcreteSecurity.Whir.Round` writes them: fold, log domain, dimension,
    // queries, out-of-domain samples of the next oracle, and `j` of `eta = sqrt(rho) j / 1024`.
    let rounds: Vec<String> = s
        .rounds
        .iter()
        .map(|r| {
            let j = (r.eta * 1024.0 / r.rate.sqrt()).round() as usize;
            format!("<{}, {}, {}, {}, {}, {}>", r.fold_vars, r.log_domain, r.dim, r.queries, r.ood_next, j)
        })
        .collect();
    format!(
        "{:?}, {} vars, domains 2^[{}], folds [{}], queries [{}], out-of-domain points {}, grind {}, rbr {:.2} bits (needs {:.2}), qrom {:.2}, rounds [{}]",
        s.config.regime,
        s.config.num_vars,
        domains.join(","),
        folds.join(","),
        queries.join(","),
        s.ood0,
        s.rounds[0].grind_bits,
        s.rbr_bits,
        s.required_rbr_bits,
        s.qrom_bits,
        rounds.join(", "),
    )
}

fn instance(n: usize) -> (Vec<Fp>, Vec<(Vec<Ext5>, Ext5)>) {
    let mut rng = XofRng::from_seed([n as u8; 32]);
    let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
    let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
    let v = mle_eval_base(&evals, &z);
    (evals, vec![(z, v)])
}

fn only(phase: &str, n: usize) {
    let (evals, claims) = instance(n);
    let t0 = Instant::now();
    match phase {
        "plain-commit" | "plain-open" => {
            let params = WhirParams::new(n, false).expect("a shipped plan");
            let (_, state) = commit(&params, &evals, &mut XofRng::from_seed([1; 32]));
            if phase == "plain-open" {
                state.open_transparent(&claims, &mut Transcript::new(b"bench")).expect("opens");
            }
        }
        "lift-commit" | "lift-open" => {
            let params = LiftParams::new(n).expect("a lifted plan");
            let (_, state) = lift::commit(&params, &evals, &mut Transcript::new(b"bench/commit"));
            if phase == "lift-open" {
                lift::open(&params, &state, &claims, &mut Transcript::new(b"bench")).expect("opens");
            }
        }
        other => panic!("unknown phase {other}"),
    }
    println!("{phase} n={n}: {:.1} ms", t0.elapsed().as_secs_f64() * 1e3);
}

fn main() {
    let mut reps = 5usize;
    let mut phase: Option<String> = None;
    let mut sizes = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--reps" => reps = args.next().and_then(|x| x.parse().ok()).expect("--reps R"),
            "--only" => phase = Some(args.next().expect("--only PHASE")),
            x => sizes.push(x.parse::<usize>().expect("a size n")),
        }
    }
    if sizes.is_empty() {
        sizes = vec![16, 18, 20];
    }
    if let Some(p) = phase {
        sizes.iter().for_each(|&n| only(&p, n));
        return;
    }
    println!("threads {}, {reps} runs per phase, times in ms as least / median", dsig_field::par::threads());
    for n in sizes {
        let (evals, claims) = instance(n);

        let plain = WhirParams::new(n, false).expect("a shipped plan");
        let (c_min, c_med, (commitment, state)) = timed(reps, || commit(&plain, &evals, &mut XofRng::from_seed([1; 32])));
        let (o_min, o_med, proof) =
            timed(reps, || state.open_transparent(&claims, &mut Transcript::new(b"bench")).expect("opens"));
        let (v_min, v_med, ok) =
            timed(reps.max(20), || verify(&plain, &commitment, &claims, &proof, &mut Transcript::new(b"bench")));
        ok.expect("the plain opening verifies");
        println!("n = {n}");
        println!("  plain plan: {}", plan(&plain.schedule));
        println!(
            "  plain   commit {c_min:9.2} / {c_med:9.2}   open {o_min:9.2} / {o_med:9.2}   verify {v_min:7.3} / {v_med:7.3}   proof {} B   commitment {} B",
            proof.to_bytes().len(),
            commitment.to_bytes().len(),
        );

        let lifted = LiftParams::new(n).expect("a lifted plan");
        let (lc_min, lc_med, (lcommitment, lstate)) =
            timed(reps, || lift::commit(&lifted, &evals, &mut Transcript::new(b"bench/commit")));
        let (lo_min, lo_med, lproof) =
            timed(reps, || lift::open(&lifted, &lstate, &claims, &mut Transcript::new(b"bench")).expect("opens"));
        let pinned = lcommitment.pin(&lifted, &mut Transcript::new(b"bench/commit")).expect("pins");
        let (lv_min, lv_med, lok) =
            timed(reps.max(20), || lift::verify(&lifted, &pinned, &claims, &lproof, &mut Transcript::new(b"bench")));
        lok.expect("the lifted opening verifies");
        println!("  lifted plan: {} rows, leaf {} values, {}", lifted.rows(), lifted.leaf_len(), plan(&lifted.schedule));
        println!(
            "  lifted  commit {lc_min:9.2} / {lc_med:9.2}   open {lo_min:9.2} / {lo_med:9.2}   verify {lv_min:7.3} / {lv_med:7.3}   proof {} B   commitment {} B",
            lproof.to_bytes().len(),
            lcommitment.to_bytes().len(),
        );
        println!(
            "  plain / lifted: commit {:.2}x, open {:.2}x, commit + open {:.2}x, verify {:.2}x, proof bytes {:.2}x",
            c_min / lc_min,
            o_min / lo_min,
            (c_min + o_min) / (lc_min + lo_min),
            v_min / lv_min,
            proof.to_bytes().len() as f64 / lproof.to_bytes().len() as f64,
        );
    }
}

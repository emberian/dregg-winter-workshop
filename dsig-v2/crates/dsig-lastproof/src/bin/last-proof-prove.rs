// SPDX-License-Identifier: AGPL-3.0-or-later
//! `last-proof-prove PLAN [PROOF]`: proves the run the tests prove under the plan in the file `PLAN`, says how long each part took, and
//! writes the proof to `PROOF`.

use dsig_lastproof::prover::{Plan, prove_timed};
use dsig_lastproof::run::Run;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some(plan) = args.get(1).and_then(|p| std::fs::read_to_string(p).ok()).and_then(|t| Plan::read(&t)) else {
        eprintln!("usage: last-proof-prove PLAN [PROOF]");
        std::process::exit(2);
    };
    let start = Instant::now();
    let mut last = start;
    let mut part = |name: &str| {
        let now = Instant::now();
        println!("{:8.3} s  {name}", (now - last).as_secs_f64());
        last = now;
    };
    let run = Run::new(plan.k, [3, 5, 7], [11 << 40, 13, 17 << 60], [19, 23 << 32, 29]);
    part("the run and its table");
    let proof = prove_timed(&plan, &run, &mut part);
    println!("{:8.3} s  in all, {} threads; {} B of proof for 2^{} values", start.elapsed().as_secs_f64(), rayon::current_num_threads(), proof.len(), plan.k);
    if let Some(out) = args.get(2) {
        std::fs::write(out, &proof).unwrap();
    }
}

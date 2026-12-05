//! Assignment backend measurement: log-domain ε-scaled Sinkhorn (`f64` and fixed-point) with an
//! exact polish. JSON lines on stdout:
//!
//! * `hungarian`: the cold exact solver (ground truth, and the baseline the polish is against);
//! * `exact_dual`: the first iteration at which the rounded row potentials extract an exact
//!   optimal dual (no polish), and the wall time of exactly that many iterations;
//! * `certify`: Sinkhorn for a fixed budget, then the polish and the exact check, with
//!   augmentations, dual steps, and certificate bits.
//!
//! Deterministic instances; run with `-C target-cpu=native`.
use dsig_dark_coord::optcert::assignment::{Assignment, Family, solve};
use dsig_dark_coord::optcert::sinkhorn::{Arith, Params, Schedule, certify, engine, iterations_to_exact_dual, scaled_costs};
use std::time::Instant;

const CAP: usize = 4096;
const SEEDS: u64 = 5;

fn ms(d: std::time::Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

fn main() {
    let families = [
        Family::Uniform { c_max: 100 },
        Family::Uniform { c_max: 1000 },
        Family::Uniform { c_max: 10_000 },
        Family::Tied { levels: 16, step: 1 },
    ];
    let schedules = [(1.02, 4.0), (1.05, 4.0), (1.05, 16.0)];
    let budgets = [0usize, 16, 64, 256, 1024];
    for n in [64usize, 256] {
        for fam in families {
            for seed in 0..SEEDS {
                let a = Assignment::generate(n, fam, seed);
                let head = format!("\"n\":{n},\"family\":\"{}\",\"C\":{},\"seed\":{seed}", fam.label(), fam.c_max());
                let t = Instant::now();
                let cold = solve(&a);
                let cold_ms = ms(t.elapsed());
                let opt = cold.cost;
                println!(
                    "{{\"kind\":\"hungarian\",{head},\"opt\":{opt},\"augmentations\":{},\"dual_steps\":{},\"scans\":{},\"ms\":{cold_ms:.4}}}",
                    cold.augmentations, cold.dual_steps, cold.scans
                );
                for arith in [Arith::F64, Arith::Fixed] {
                    for (growth, kappa) in schedules {
                        let s = Schedule::for_instance(n, a.c_max(), growth, kappa);
                        let costs = scaled_costs(&a, None).expect("instance in the engine domain");
                        let mut e = engine(arith, n, &costs);
                        let hit = iterations_to_exact_dual(&a, e.as_mut(), &s, opt, CAP).expect("engine stayed in its domain");
                        // time exactly the iterations that were needed (or the cap), without the
                        // per-iteration oracle comparison
                        let iters = hit.unwrap_or(CAP);
                        let mut e = engine(arith, n, &costs);
                        let t = Instant::now();
                        for k in 0..iters {
                            e.step(s.beta(k)).expect("engine stayed in its domain");
                        }
                        let u = e.rounded_u().expect("potentials round into i64");
                        let wall = ms(t.elapsed());
                        std::hint::black_box(u);
                        println!(
                            "{{\"kind\":\"exact_dual\",{head},\"arith\":\"{}\",\"growth\":{growth},\"kappa\":{kappa},\"beta_max\":{:.3},\"iters\":{},\"cap\":{CAP},\"ms\":{wall:.3},\"us_per_iter\":{:.3}}}",
                            arith.label(),
                            s.beta_max,
                            hit.map_or("null".into(), |h| h.to_string()),
                            wall * 1e3 / iters as f64
                        );
                    }
                    for &iters in &budgets {
                        for (perturb, guided) in [(None, false), (None, true), (Some(seed + 1000), false), (Some(seed + 1000), true)] {
                            if (perturb.is_some() || guided) && iters == 0 {
                                continue;
                            }
                            let p = Params { arith, iters, growth: 1.05, kappa: 4.0, perturb, guided };
                            let t = Instant::now();
                            let c = certify(&a, &p).unwrap_or_else(|e| panic!("certify failed: {e:?} on {head}"));
                            let total = ms(t.elapsed());
                            assert_eq!(c.cost, opt, "certified value differs from the cold solver on {head}");
                            println!(
                                "{{\"kind\":\"certify\",{head},\"arith\":\"{}\",\"perturb\":{},\"guided\":{guided},\"growth\":1.05,\"kappa\":4,\"sinkhorn_iters\":{iters},\"exact_before_polish\":{},\"augmentations\":{},\"dual_steps\":{},\"scans\":{},\"work\":{},\"cert_bits\":{},\"sinkhorn_ms\":{:.3},\"polish_ms\":{:.4},\"check_ms\":{:.3},\"total_ms\":{total:.3}}}",
                                arith.label(),
                                perturb.is_some(),
                                c.exact_before_polish,
                                c.augmentations,
                                c.dual_steps,
                                c.scans,
                                iters + c.augmentations,
                                c.certificate.max_bits(),
                                ms(c.timing.sinkhorn),
                                ms(c.timing.polish),
                                ms(c.timing.check),
                            );
                        }
                    }
                }
            }
        }
    }
}

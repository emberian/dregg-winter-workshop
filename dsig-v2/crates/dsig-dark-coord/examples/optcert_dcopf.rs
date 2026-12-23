//! Warm-started exact dual simplex across the DC-OPF step: pivots, time and certificate size.
//!
//! `cargo run --release --example optcert_dcopf -- <50|300> <seed_from> <seed_to>` prints one
//! JSON line per seed.
use dsig_dark_coord::optcert::dcopf::{BUS300, BUS50, DcOpf};
use dsig_dark_coord::optcert::lp::{GapBound, to_f64};
use dsig_dark_coord::optcert::simplex;
use num_traits::Zero;
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let size = if a.get(1).map(String::as_str) == Some("300") { BUS300 } else { BUS50 };
    let from: u64 = a.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
    let to: u64 = a.get(3).and_then(|s| s.parse().ok()).unwrap_or(from + 4);
    let cap = 50 * (size.lines + size.buses);
    for seed in from..to {
        let t = Instant::now();
        let net = DcOpf::generate(size, seed);
        let gen_ms = t.elapsed().as_secs_f64() * 1e3;
        let step = net.step();
        let (lb, ls) = (net.lp(), step.lp());
        let t = Instant::now();
        let base = match simplex::solve(&lb, None, cap) {
            Ok(r) => r,
            Err(e) => {
                println!("{{\"buses\":{},\"seed\":{seed},\"base_error\":\"{e:?}\"}}", size.buses);
                continue;
            }
        };
        let base_ms = t.elapsed().as_secs_f64() * 1e3;
        let run = |warm: Option<&simplex::Basis>| {
            let t = Instant::now();
            let fl = simplex::solve_float(&ls, warm, cap);
            let float_ms = t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            let ex = simplex::solve(&ls, warm, cap);
            let total_ms = t.elapsed().as_secs_f64() * 1e3;
            (fl.map(|(_, p)| p), ex, float_ms, total_ms - float_ms)
        };
        let (wp, wex, wf, wx) = run(Some(&base.basis));
        let (cp, cex, cf, cx) = run(None);
        let vb = lb.objective(&base.certificate.x);
        let line = |name: &str, p: Result<usize, simplex::SimplexError>, ex: &Result<simplex::SimplexResult, simplex::SimplexError>, f: f64, x: f64| match ex {
            Ok(r) => {
                let v = r.certificate.check(&ls, &GapBound::Absolute(Zero::zero())).expect("solve returns only checked certificates");
                format!(
                    "\"{name}_pivots\":{},\"{name}_float_ms\":{f:.2},\"{name}_exact_ms\":{x:.2},\"{name}_bits\":{},\"{name}_lift\":{},\"{name}_opt\":{:.4}",
                    p.map_or("null".to_string(), |n| n.to_string()),
                    r.cert_bits,
                    r.lifting_steps,
                    to_f64(&v.primal)
                )
            }
            Err(e) => format!("\"{name}_error\":\"{e:?}\""),
        };
        if matches!(cex, Err(simplex::SimplexError::Infeasible)) {
            // certify the infeasibility: the elastic relaxation's exact optimum is the least
            // total row violation, and its dual bound proves it
            let e = ls.elastic(&dsig_dark_coord::optcert::lp::q(1_000_000));
            match simplex::solve(&e, None, cap) {
                Ok(r) => {
                    let v = r.certificate.check(&e, &GapBound::Absolute(Zero::zero())).expect("solve returns only checked certificates");
                    println!("{{\"buses\":{},\"seed\":{seed},\"step_infeasible_by\":{:.4}}}", size.buses, to_f64(&v.dual));
                }
                Err(e) => println!("{{\"buses\":{},\"seed\":{seed},\"step_elastic_error\":\"{e:?}\"}}", size.buses),
            }
            continue;
        }
        println!(
            "{{\"buses\":{},\"seed\":{seed},\"vars\":{},\"rows\":{},\"nnz\":{},\"gen_ms\":{gen_ms:.1},\"base_ms\":{base_ms:.1},\"base_pivots\":{},\"base_opt\":{:.4},{},{}}}",
            size.buses,
            ls.vars(),
            ls.rows.len(),
            ls.rows.iter().map(|r| r.coeffs.len()).sum::<usize>(),
            base.pivots,
            to_f64(&vb),
            line("warm", wp, &wex, wf, wx),
            line("cold", cp, &cex, cf, cx)
        );
    }
}

//! PDHG iterations to a certified 0.5% gap on the DC-OPF step, per variant and start.
//!
//! `cargo run --release --example optcert_dcopf_pdhg -- <50|300> <seed_from> <seed_to> [max_iters]`
//! prints one JSON line per (seed, margin, start, arithmetic, heuristics).
use dsig_dark_coord::optcert::dcopf::{BUS300, BUS50, DcOpf};
use dsig_dark_coord::optcert::lp::{GapBound, q_frac, to_f64};
use dsig_dark_coord::optcert::pdhg::{self, Arith, Options};
use dsig_dark_coord::optcert::simplex;
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let size = if a.get(1).map(String::as_str) == Some("300") { BUS300 } else { BUS50 };
    let from: u64 = a.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
    let to: u64 = a.get(3).and_then(|s| s.parse().ok()).unwrap_or(from + 4);
    let max_iters: usize = a.get(4).and_then(|s| s.parse().ok()).unwrap_or(5000);
    let gap = GapBound::Relative(q_frac(1, 200));
    for seed in from..to {
        let net = DcOpf::generate(size, seed);
        let step = net.step();
        let (lb, ls) = (net.lp(), step.lp());
        let cap = 50 * (size.lines + size.buses);
        let (Ok(base), Ok(opt)) = (simplex::solve(&lb, None, cap), simplex::solve(&ls, None, cap)) else {
            println!("{{\"buses\":{},\"seed\":{seed},\"error\":\"exact reference failed\"}}", size.buses);
            continue;
        };
        let wx: Vec<f64> = base.certificate.x.iter().map(to_f64).collect();
        let wy: Vec<f64> = base.certificate.y.iter().map(to_f64).collect();
        let o = to_f64(&ls.objective(&opt.certificate.x));
        let nu = step.units.len();
        for margin in [(1, 1000), (2, 1000), (5, 1000), (1, 100)] {
            let tight = ls.tightened(&q_frac(margin.0, margin.1), |j| j >= nu, &q_frac(0, 1)).expect("margins below one half");
            for warm in [false, true] {
                for (aname, arith) in [("f64", Arith::F64), ("fx16", Arith::Fixed { frac_bits: 16 }), ("fx32", Arith::Fixed { frac_bits: 32 })] {
                    for (hname, adaptive, weights) in [("pdlp", true, true), ("pdlp-fixed-weight", true, false), ("vanilla", false, false)] {
                        if hname != "pdlp" && arith != Arith::F64 {
                            continue; // the fixed-point runs already use the public schedule
                        }
                        let opts = Options { arith, adaptive_step: adaptive, primal_weight_updates: weights, restarts: true, max_iters, ..Options::default() };
                        let t = Instant::now();
                        let r = pdhg::solve(&ls, &tight, &gap, &opts, warm.then_some((&wx[..], &wy[..])));
                        let ms = t.elapsed().as_secs_f64() * 1e3;
                        let tail = match r {
                            Ok(r) => {
                                let v = r.certificate.check(&ls, &gap).expect("solve returns only checked certificates");
                                format!(
                                    "\"iters\":{},\"restarts\":{},\"attempts\":{},\"bits\":{},\"primal_over_opt\":{:.6},\"dual_under_opt\":{:.6}",
                                    r.iterations,
                                    r.restarts,
                                    r.extraction_attempts,
                                    r.cert_bits,
                                    to_f64(&v.primal) / o - 1.0,
                                    1.0 - to_f64(&v.dual) / o
                                )
                            }
                            Err(pdhg::PdhgError::NoCertificateWithin { iters, screened_out, attempts, last_refusal }) => {
                                let why: String = last_refusal.unwrap_or_default().chars().filter(|c| c.is_alphanumeric() || *c == ' ').take(40).collect();
                                format!("\"error\":\"none within {iters}\",\"screened_out\":{screened_out},\"attempts\":{attempts},\"last_refusal\":\"{why}\"")
                            }
                            Err(e) => format!("\"error\":\"{e:?}\""),
                        };
                        println!(
                            "{{\"buses\":{},\"seed\":{seed},\"margin\":{},\"start\":\"{}\",\"arith\":\"{aname}\",\"heur\":\"{hname}\",\"ms\":{ms:.1},{tail}}}",
                            size.buses,
                            margin.0 as f64 / margin.1 as f64,
                            if warm { "warm" } else { "cold" }
                        );
                    }
                }
            }
        }
    }
}

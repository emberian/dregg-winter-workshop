//! Seed size, dealer time and per-party expansion time of the three-party matrix-triple PCG
//! (`dark_nonlin::matpcg`), single-threaded, plus the clear `n x n` product on the same core.
//!
//! Usage: `bench_matpcg [--m 7] [--e 8] [--c 2] [--t 64] [--json PATH]`.
//! Checks `sum_p C_p = (sum_p A_p)(sum_p B_p)` on slot 0 and on the last slot before reporting.

use dark_nonlin::field61::fp61_add;
use dark_nonlin::matpcg::{batch_mm_acc, expand, gen3, ExpandTimes, Params, Public};
use std::time::Instant;

fn arg(args: &[String], k: &str, d: usize) -> usize {
    args.iter().position(|a| a == k).map(|i| args[i + 1].parse().expect(k)).unwrap_or(d)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let p = Params { m: arg(&args, "--m", 7), e: arg(&args, "--e", 8), c: arg(&args, "--c", 2), t: arg(&args, "--t", 64) };
    p.validate().unwrap();
    let json = args.iter().position(|a| a == "--json").map(|i| args[i + 1].clone());
    let (n, nb) = (p.n(), p.big_n());
    let nn = n * n;
    eprintln!("params {p:?}: n = {n}, N = {nb}, |G| = 2^{}", p.bits());

    let t0 = Instant::now();
    let pb = Public::new(p, [0x5a; 16]);
    let public_s = t0.elapsed().as_secs_f64();
    let t0 = Instant::now();
    let keys = gen3(&pb, [0x17; 16]).expect("cuckoo placement failed; rerun with another dealer seed");
    let gen_s = t0.elapsed().as_secs_f64();
    let seed: Vec<usize> = keys.iter().map(|k| k.seed_bytes()).collect();

    let mut shares = Vec::new();
    let mut per_party = Vec::new();
    for k in &keys {
        let mut tm = ExpandTimes::default();
        let t0 = Instant::now();
        shares.push(expand(&pb, k, &mut tm));
        per_party.push((t0.elapsed().as_secs_f64(), tm));
        eprintln!("party {} expanded in {:.2} s: {tm:?}", k.id, per_party.last().unwrap().0);
    }

    // Check the correlation on the first and last slot.
    let mut ok = true;
    for l in [0, nb - 1] {
        let sl = |v: &Vec<u64>| -> Vec<u64> { v[l * nn..(l + 1) * nn].to_vec() };
        let sum = |f: &dyn Fn(usize) -> Vec<u64>| -> Vec<u64> {
            let (x, y, z) = (f(0), f(1), f(2));
            (0..nn).map(|k| fp61_add(fp61_add(x[k], y[k]), z[k])).collect()
        };
        let a = sum(&|q| sl(&shares[q].a));
        let b = sum(&|q| sl(&shares[q].b));
        let c = sum(&|q| sl(&shares[q].c));
        let mut ab = vec![0u64; nn];
        batch_mm_acc(n, &a, &b, &mut ab);
        ok &= ab == c;
    }
    assert!(ok, "triple relation fails");

    // Clear n x n products on the same core (the batch kernel the expansion uses).
    let reps = 64.min(nb);
    let x: Vec<u64> = shares[0].a[..reps * nn].to_vec();
    let y: Vec<u64> = shares[0].b[..reps * nn].to_vec();
    let mut z = vec![0u64; reps * nn];
    let t0 = Instant::now();
    batch_mm_acc(n, &x, &y, &mut z);
    let mm_ms = t0.elapsed().as_secs_f64() * 1e3 / reps as f64;

    let exp_ms: Vec<f64> = per_party.iter().map(|(s, _)| s * 1e3 / nb as f64).collect();
    let mean_exp = exp_ms.iter().sum::<f64>() / 3.0;
    eprintln!("batch code: {} buckets, {} leaf words per product evaluation ({:.2} |G|)", pb.layout.buckets, pb.layout.eval_words(), pb.layout.eval_words() as f64 / p.len() as f64);
    println!("n {n} N {nb} c {} t {}  seed/party/triple {:.0} B  gen {:.2} s ({:.3} ms/triple)  expand/party {:.2} ms/triple  MM(n) {:.3} ms  ratio {:.1}",
        p.c, p.t, seed[0] as f64 / nb as f64, gen_s, gen_s * 1e3 / nb as f64, mean_exp, mm_ms, mean_exp / mm_ms);
    if let Some(path) = json {
        let times: Vec<String> = per_party
            .iter()
            .map(|(s, t)| format!("{{\"total_s\":{s:.4},\"sparse_dense_s\":{:.4},\"spfss_s\":{:.4},\"psi_s\":{:.4},\"matmul_s\":{:.4}}}", t.sparse_dense, t.spfss, t.psi, t.matmul))
            .collect();
        let body = format!(
            "{{\"bench\":\"bench_matpcg\",\"m\":{},\"e\":{},\"n\":{n},\"N\":{nb},\"c\":{},\"t\":{},\"threads\":1,\"public_s\":{public_s:.4},\"gen_s\":{gen_s:.4},\"seed_bytes_per_party\":{:?},\"seed_bytes_per_party_per_triple\":{:.1},\"expand_ms_per_triple_per_party\":{:?},\"clear_mm_ms\":{mm_ms:.4},\"expand_over_clear_mm\":{:.2},\"parties\":[{}],\"relation_checked_slots\":[0,{}],\"buckets\":{},\"eval_words_per_product\":{}}}\n",
            p.m, p.e, p.c, p.t, seed, seed[0] as f64 / nb as f64, exp_ms, mean_exp / mm_ms, times.join(","), nb - 1, pb.layout.buckets, pb.layout.eval_words()
        );
        std::fs::write(&path, body).unwrap();
        eprintln!("wrote {path}");
    }
}

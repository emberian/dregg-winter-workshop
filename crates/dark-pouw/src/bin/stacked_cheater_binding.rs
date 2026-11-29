// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-nonce mining time and ticket validity of the honest miner, the stacked-`H` cheater (`A = B = 0`) and a
//! zero-activation miner on the registered weight, on one plane at `r = 128`, the same header for all three.
//! Usage: `stacked_cheater_binding [out.json] [threads]` (`0` or absent: all cores; build with `-C target-cpu=native`).

use dark_pouw::cheater::{denoise_plane_honest, mine_plane_honest, solve_plane_stacked_cheater};
use dark_pouw::par::{num_threads, set_num_threads};
use dark_pouw::pouw::{DigestMode, Dims, Header, Job, MineStats, TranscriptMode};
use dark_pouw::proof_freivalds::{prove_winning_tile, verify_winning_tile};
use dark_pouw::weight_binding::{verify_winning_tile_registered, WeightTree};
use dark_pouw::primes18;
use hfhss_benches::SplitMix64;
use std::time::Instant;

const REPS: usize = 5;

fn min_ms<T>(mut f: impl FnMut() -> T) -> (f64, T) {
    let mut out = f();
    let mut best = f64::INFINITY;
    for _ in 0..REPS {
        let t = Instant::now();
        out = f();
        best = best.min(t.elapsed().as_secs_f64() * 1e3);
    }
    (best, out)
}

fn cpu_model() -> String {
    if let Ok(info) = std::fs::read_to_string("/proc/cpuinfo") {
        if let Some(line) = info.lines().find(|l| l.starts_with("model name")) {
            return line.split_once(':').map(|(_, v)| v.trim().to_string()).unwrap_or_default();
        }
    }
    std::process::Command::new("sysctl").args(["-n", "machdep.cpu.brand_string"]).output().ok()
        .and_then(|o| String::from_utf8(o.stdout).ok()).map(|v| v.trim().to_string()).filter(|v| !v.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

fn prove_and_check(job: &Job, h: &Header, st: &MineStats, wtree: &WeightTree, target: u64) -> (bool, bool) {
    let (i, l, j, su, sv) = st.best_at;
    let pf = prove_winning_tile(job, h, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
    let dm = DigestMode::TurboShake256;
    let root_only = verify_winning_tile(h, &job.dims, &job.primes, &pf, dm, target);
    let registered = verify_winning_tile_registered(h, &job.dims, &job.primes, &pf, dm, target, &wtree.record, &wtree.open(&pf));
    (root_only, registered)
}

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| "stacked_cheater_binding.json".into());
    let threads: usize = std::env::args().nth(2).map(|v| v.parse().expect("threads must be a number")).unwrap_or(0);
    set_num_threads(threads);
    let primes = primes18()[..1].to_vec();
    let p = primes[0].p as u64;
    let (tm, dm) = (TranscriptMode::ProductTile, DigestMode::TurboShake256);
    let mut rows = Vec::new();
    for &(m, k, n) in &[(128usize, 1024usize, 3584usize), (128, 3584, 1024), (16, 1024, 3584)] {
        let d = Dims { m, k, n, r: 128 };
        let mut rng = SplitMix64::new(0xc0de ^ (m * k * n) as u64);
        let a = vec![(0..m * k).map(|_| (rng.next_u64() % p) as u8).collect::<Vec<u8>>()];
        let w = vec![(0..k * n).map(|_| (rng.next_u64() % p) as u8).collect::<Vec<u8>>()];
        let wtree = WeightTree::commit(k, n, 128, &primes, &w);
        let subtiles = d.transcript_subtiles() as u64;
        let target = u64::MAX / (subtiles / 4).max(1);
        let sigma = [0x5a; 32];
        let job = Job::commit(d, primes.clone(), a.clone(), w.clone());
        let zjob = Job::commit(d, primes.clone(), vec![vec![0u8; m * k]], vec![vec![0u8; k * n]]);
        let ajob = Job::commit(d, primes.clone(), vec![vec![0u8; m * k]], w.clone());
        let (h, hz, ha) = (
            Header { sigma, eta: 1, root: job.root() },
            Header { sigma, eta: 1, root: zjob.root() },
            Header { sigma, eta: 1, root: ajob.root() },
        );
        let (hon_ms, (c_prime, hon_st, _)) = min_ms(|| mine_plane_honest(&job, &h, 0, tm, dm, target, true));
        let (den_ms, _) = min_ms(|| denoise_plane_honest(&job, &h, 0, c_prime.clone()));
        let (stk_ms, stk_st) = min_ms(|| solve_plane_stacked_cheater(&d, &primes[0], &hz, 0, tm, dm, target, true));
        let (za_ms, (_, za_st, _)) = min_ms(|| mine_plane_honest(&ajob, &ha, 0, tm, dm, target, true));
        assert_eq!((hon_st.subtiles, stk_st.subtiles, za_st.subtiles), (subtiles, subtiles, subtiles));
        let hon_v = prove_and_check(&job, &h, &hon_st, &wtree, u64::MAX);
        let stk_v = prove_and_check(&zjob, &hz, &stk_st, &wtree, u64::MAX);
        let za_v = prove_and_check(&ajob, &ha, &za_st, &wtree, u64::MAX);
        println!(
            "M={m} K={k} N={n}: honest {hon_ms:.2} ms/nonce (+{den_ms:.2} ms denoise once) | stacked A=B=0 {stk_ms:.2} ms ({:.2}x) valid root-only {} registered {} | zero-A on W {za_ms:.2} ms ({:.2}x) registered {}",
            hon_ms / stk_ms, stk_v.0, stk_v.1, hon_ms / za_ms, za_v.1
        );
        assert!(hon_v.0 && hon_v.1 && stk_v.0 && !stk_v.1 && za_v.1);
        rows.push(format!(
            "    {{\"m\": {m}, \"k\": {k}, \"n\": {n}, \"r\": 128, \"subtiles_per_nonce\": {subtiles}, \"honest_mine_ms_per_nonce\": {hon_ms:.3}, \"honest_denoise_ms_once\": {den_ms:.3}, \
\"stacked_zero_job_ms_per_nonce\": {stk_ms:.3}, \"honest_over_stacked\": {:.4}, \"stacked_proof_root_only_valid\": {}, \"stacked_proof_registered_valid\": {}, \
\"zero_a_registered_w_ms_per_nonce\": {za_ms:.3}, \"honest_over_zero_a\": {:.4}, \"zero_a_proof_registered_valid\": {}, \"honest_proof_registered_valid\": {}}}",
            hon_ms / stk_ms, stk_v.0, stk_v.1, hon_ms / za_ms, za_v.1, hon_v.1
        ));
    }
    let json = format!(
        "{{\n  \"what\": \"per-nonce mining time, one plane (p = {p}), TurboSHAKE256 ProductTile tickets, min of {REPS} after one warm-up; validity of each strategy's winning proof under the root-only and the registered-weight verifier\",\n  \"cpu\": {:?},\n  \"threads\": {},\n  \"rows\": [\n{}\n  ]\n}}\n",
        cpu_model(), num_threads(), rows.join(",\n")
    );
    std::fs::write(&out, json).expect("write results");
    println!("wrote {out}");
}

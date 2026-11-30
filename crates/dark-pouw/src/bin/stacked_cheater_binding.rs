// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-nonce mining time and ticket validity of the honest miner, the stacked-`H` cheater (`A = B = 0`) and a
//! zero-activation miner on the registered weight, on one plane at `r = 128`: same sigma, nonce and target for all, each on
//! its own job root. `honest_denoise_ms_once` includes recomputing that nonce's noise and `B'`.
//! Usage: `stacked_cheater_binding [out.json] [threads]` (`0` or absent: all cores; build with `-C target-cpu=native`).

use dark_pouw::cheater::{denoise_plane_honest, mine_plane_honest, mine_plane_honest_reassoc, solve_plane_stacked_cheater};
use dark_pouw::par::{num_threads, set_num_threads};
use dark_pouw::pouw::{DigestMode, Dims, Header, Job, MineStats, TranscriptMode};
use dark_pouw::proof_freivalds::{prove_winning_tile, verify_winning_tile};
use dark_pouw::weight_binding::{derandomize_product, verify_winning_tile_registered, WeightTree};
use dark_pouw::primes18;
use hfhss_benches::SplitMix64;
use std::time::Instant;

const ROUNDS: usize = 9;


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

/// From nonce 1 on, the first nonce whose transcript has a ticket below `target` (`mine` returns the plane's stats);
/// its best tile is proved and checked at that same `target` by the root-only and the registered-weight verifier.
fn first_win_validity(
    job: &Job, sigma: [u8; 32], wtree: &WeightTree, target: u64, mine: impl Fn(&Header) -> MineStats,
) -> (bool, bool, u64) {
    for eta in 1u64.. {
        let h = Header { sigma, eta, root: job.root() };
        let st = mine(&h);
        if st.winners == 0 {
            continue;
        }
        let (i, l, j, su, sv) = st.best_at;
        let pf = prove_winning_tile(job, &h, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let dm = DigestMode::TurboShake256;
        let root_only = verify_winning_tile(&h, &job.dims, &job.primes, &pf, dm, target);
        let registered = verify_winning_tile_registered(&h, &job.dims, &job.primes, &pf, dm, target, &wtree.record, &wtree.open(&pf));
        return (root_only, registered, eta);
    }
    unreachable!()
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
        // Registry side, once per weight: tree, and the randomized weight W S every valid job mines.
        let t_reg = Instant::now();
        let wtree = WeightTree::commit(k, n, 128, &primes, &w);
        let tree_ms = t_reg.elapsed().as_secs_f64() * 1e3;
        let w_rand = wtree.randomized_planes(&primes);
        let subtiles = d.transcript_subtiles() as u64;
        let target = u64::MAX / (subtiles / 4).max(1);
        let sigma = [0x5a; 32];
        let job = Job::commit(d, primes.clone(), a.clone(), w_rand.clone());
        let zjob = Job::commit(d, primes.clone(), vec![vec![0u8; m * k]], vec![vec![0u8; k * n]]);
        let ajob = Job::commit(d, primes.clone(), vec![vec![0u8; m * k]], w_rand.clone());
        let (h, hz, ha) = (
            Header { sigma, eta: 1, root: job.root() },
            Header { sigma, eta: 1, root: zjob.root() },
            Header { sigma, eta: 1, root: ajob.root() },
        );
        // Pre-randomizer baseline: the same honest miner on the raw weight (what the randomizer changes per nonce).
        let rawjob = Job::commit(d, primes.clone(), a.clone(), w.clone());
        let hraw = Header { sigma, eta: 1, root: rawjob.root() };
        // Interleaved rounds: every strategy once per round, the minimum per strategy over ROUNDS rounds, so that load
        // drifting on a shared host hits all strategies alike.
        let (hon_st, c_prime) = { let (c, st, _) = mine_plane_honest(&job, &h, 0, tm, dm, target, true); (st, c) };
        let c_den = denoise_plane_honest(&job, &h, 0, c_prime.clone());
        let stk_st = solve_plane_stacked_cheater(&d, &primes[0], &hz, 0, tm, dm, target, true);
        let za_st = mine_plane_honest(&ajob, &ha, 0, tm, dm, target, true).1;
        let hr_st = mine_plane_honest_reassoc(&job, &h, 0, tm, dm, target, true).1;
        let zr_st = mine_plane_honest_reassoc(&ajob, &ha, 0, tm, dm, target, true).1;
        let mut best = [f64::INFINITY; 9];
        let time = |f: &mut dyn FnMut()| { let t = Instant::now(); f(); t.elapsed().as_secs_f64() * 1e3 };
        for _ in 0..ROUNDS {
            let ts = [
                time(&mut || { mine_plane_honest(&job, &h, 0, tm, dm, target, true); }),
                time(&mut || { denoise_plane_honest(&job, &h, 0, c_prime.clone()); }),
                time(&mut || { derandomize_product(&c_den, m, n, 128, &primes[0], &wtree.record.root, 0); }),
                time(&mut || { mine_plane_honest_reassoc(&rawjob, &hraw, 0, tm, dm, target, true); }),
                time(&mut || { solve_plane_stacked_cheater(&d, &primes[0], &hz, 0, tm, dm, target, true); }),
                time(&mut || { mine_plane_honest(&ajob, &ha, 0, tm, dm, target, true); }),
                time(&mut || { mine_plane_honest_reassoc(&job, &h, 0, tm, dm, target, true); }),
                time(&mut || { mine_plane_honest_reassoc(&ajob, &ha, 0, tm, dm, target, true); }),
                time(&mut || { wtree.randomized_planes(&primes); }),
            ];
            for (b, t) in best.iter_mut().zip(ts) {
                *b = b.min(t);
            }
        }
        let [hon_ms, den_ms, derand_ms, raw_ms, stk_ms, za_ms, hr_ms, zr_ms, rand_ms] = best;
        assert_eq!((hon_st.subtiles, stk_st.subtiles, za_st.subtiles), (subtiles, subtiles, subtiles));
        assert_eq!((hr_st, zr_st), (hon_st, za_st), "reassociated miners reproduce the transcripts");
        let best_honest = hon_ms.min(hr_ms);
        let hon_v = first_win_validity(&job, sigma, &wtree, target, |hh| mine_plane_honest_reassoc(&job, hh, 0, tm, dm, target, true).1);
        let stk_v = first_win_validity(&zjob, sigma, &wtree, target, |hh| solve_plane_stacked_cheater(&d, &primes[0], hh, 0, tm, dm, target, true));
        let za_v = first_win_validity(&ajob, sigma, &wtree, target, |hh| mine_plane_honest_reassoc(&ajob, hh, 0, tm, dm, target, true).1);
        println!(
            "M={m} K={k} N={n}: honest {hon_ms:.2} / reassoc {hr_ms:.2} ms/nonce (+{den_ms:.2} ms denoise once) | stacked A=B=0 {stk_ms:.2} ms (best honest / stacked {:.2}x) root-only {} registered {} | zero-A on W {za_ms:.2} / reassoc {zr_ms:.2} ms (best honest / best zero-A {:.2}x) registered {}",
            best_honest / stk_ms, stk_v.0, stk_v.1, best_honest / za_ms.min(zr_ms), za_v.1
        );
        assert!(hon_v.0 && hon_v.1 && stk_v.0 && !stk_v.1 && za_v.1);
        rows.push(format!(
            "    {{\"m\": {m}, \"k\": {k}, \"n\": {n}, \"r\": 128, \"subtiles_per_nonce\": {subtiles}, \"target\": {target}, \
\"honest_mine_ms_per_nonce\": {hon_ms:.3}, \"honest_reassoc_ms_per_nonce\": {hr_ms:.3}, \"honest_denoise_ms_once\": {den_ms:.3}, \
\"raw_weight_reassoc_ms_per_nonce\": {raw_ms:.3}, \"registry_tree_ms_once_per_weight\": {tree_ms:.3}, \"randomize_w_s_ms_once_per_weight\": {rand_ms:.3}, \
\"derandomize_ms_once_per_job\": {derand_ms:.3}, \
\"stacked_zero_job_ms_per_nonce\": {stk_ms:.3}, \"best_honest_over_stacked\": {:.4}, \"stacked_proof_root_only_valid\": {}, \"stacked_proof_registered_valid\": {}, \
\"zero_a_ms_per_nonce\": {za_ms:.3}, \"zero_a_reassoc_ms_per_nonce\": {zr_ms:.3}, \"best_honest_over_best_zero_a\": {:.4}, \"zero_a_proof_registered_valid\": {}, \
\"honest_proof_registered_valid\": {}, \"validity_nonces\": [{}, {}, {}]}}",
            best_honest / stk_ms, stk_v.0, stk_v.1, best_honest / za_ms.min(zr_ms), za_v.1, hon_v.1, hon_v.2, stk_v.2, za_v.2
        ));
    }
    let json = format!(
        "{{\n  \"what\": \"per-nonce mining time, one plane (p = {p}), TurboSHAKE256 ProductTile tickets, per strategy the minimum over {ROUNDS} interleaved rounds (every strategy once per round) after one warm-up; each strategy's first winning proof at the mining target, under the root-only and the registered-weight verifier\",\n  \"cpu\": {:?},\n  \"threads\": {},\n  \"rows\": [\n{}\n  ]\n}}\n",
        cpu_model(), num_threads(), rows.join(",\n")
    );
    std::fs::write(&out, json).expect("write results");
    println!("wrote {out}");
}

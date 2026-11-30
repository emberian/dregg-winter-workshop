// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `bench_dark_pouw`: End-to-end & cache-physics benchmark suite for `Dark-PoUW`.
//! Usage: `bench_dark_pouw [quick]`

use dark_pouw::chain::{mine_block, verify_block, BlockTemplate, GENESIS_PARENT};
use dark_pouw::cheater::*;
use dark_pouw::weight_binding::WeightTree;
use dark_pouw::crt::Crt;
use dark_pouw::field::{Prime, NUM_PLANES};
use dark_pouw::gemm::{kernel_block, PackedB};
use dark_pouw::keccak_x4::arx_universal_fold_digest;
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::pouw::*;
use dark_pouw::proof_freivalds::*;
use dark_pouw::ring_fhe::{keygen_filtered, RingCtx, SeededActCt};
use dark_pouw::subring_ct_pt::{keygen_pt6, SeededPt6ActCt, SubringPt6Ctx, DELTA_PT6, PRIMES6_PT, Q_PT6};
use dark_pouw::xof::{ds, SeedSource, Ts, RATE};
use dark_pouw::{crt_mod_p61, primes18, slice_planes};
use hfhss_benches::{SplitMix64, P61};
use std::time::Instant;

fn ms<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t0 = Instant::now();
    let v = f();
    (v, t0.elapsed().as_secs_f64() * 1e3)
}

fn min_ms(reps: usize, mut f: impl FnMut()) -> f64 {
    (0..reps).map(|_| ms(&mut f).1).fold(f64::MAX, f64::min)
}

fn microbench() {
    let iters = 40_000usize;
    let pre = [0xa5u8; RATE];
    let tail = [0x3cu8; TICKET_TAIL_LEN];
    #[cfg(target_arch = "x86_64")]
    let full = [0x5au8; RATE + TICKET_TAIL_LEN];
    let sub = [0x7eu8; 256];
    let meta = [1u8; 10];
    let keys = [0x1234_5678_9abc_def0u64; 4];

    let (_, t_ts) = ms(|| (0..iters).fold(0u8, |a, _| { let mut h = Ts::new(ds::TICKET); h.absorb(&pre).absorb(&tail); a ^ h.digest()[0] }));
    let ts_gbps = (iters * 256) as f64 / (t_ts * 1e-3) / 1e9;

    #[cfg(target_arch = "x86_64")]
    let x4_gbps = if std::arch::is_x86_feature_detected!("avx2") {
        let (_, t4) = ms(|| (0..iters / 4).fold(0u8, |a, _| {
            let d = unsafe { dark_pouw::keccak_x4::turboshake256_x4([&full, &full, &full, &full], ds::TICKET) };
            a ^ d[0][0] ^ d[1][0] ^ d[2][0] ^ d[3][0]
        }));
        (iters * 256) as f64 / (t4 * 1e-3) / 1e9
    } else { 0.0 };
    #[cfg(not(target_arch = "x86_64"))]
    let x4_gbps = 0.0f64;

    let (_, t_arx) = ms(|| (0..iters).fold(0u8, |a, _| a ^ arx_universal_fold_digest(ds::TICKET, &keys, &meta, &sub)[0]));
    let arx_gbps = (iters * 256) as f64 / (t_arx * 1e-3) / 1e9;

    for r in [64usize, 128] {
        let a: Vec<i16> = (0..r * r).map(|i| (i % 251) as i16).collect();
        let b: Vec<u32> = (0..r * r).map(|i| ((i * 7) % 251) as u32).collect();
        let bp = PackedB::pack(&b, r, r);
        let mut c = vec![0u32; r * r];
        let rep = if r == 64 { 20_000 } else { 4_000 };
        let (_, tg) = ms(|| { for _ in 0..rep { kernel_block(&a, r, &bp, 0, r, 0, r, r, &mut c, r, false); } });
        let gmacs = (rep * r * r * r) as f64 / (tg * 1e-3) / 1e9;
        let eff_ts = if x4_gbps > 0.0 { x4_gbps } else { ts_gbps };
        println!(
            "MICRO r={r}: tile_gmacs={gmacs:.2} | payload_gbps: TS_scalar={ts_gbps:.3} TS_x4={x4_gbps:.3} ArxFold={arx_gbps:.3} | rho: TS_x4={:.2} Arx={:.2}",
            gmacs / eff_ts, gmacs / arx_gbps
        );
    }
}

fn sweep_shape(label: &str, m: usize, k: usize, n: usize, rs: &[usize], planes: usize, threads: usize, reps: usize) {
    set_num_threads(threads);
    let active_t = num_threads();
    println!("\n=== {label} ({m}x{k}x{n}, planes={planes}, threads={active_t}) ===");
    // `hon_*` is one nonce of honest mining (noise, A', B', fused product); `denoise_once` is the per-job denoising.
    // `c_eff_*_unbound` is honest / stacked-H with the job's B unchecked: under the weight registry
    // (`weight_binding`) the stacked miner's proofs are rejected, so it earns no valid tickets.
    println!("| r | bare_ms | hon_nohash | hon_TS_prod | hon_TS_rsum | hon_ARX | denoise_once | zero_naive | stack_nohash | stack_TS_prod | stack_TS_rsum | c_eff_prod_unbound | c_eff_rsum_unbound | gemm_ovh% | nonces | proof_B | verify_ms |");
    println!("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");

    let mut rng = SplitMix64::new((m ^ k ^ n) as u64);
    let primes: Vec<Prime> = primes18().into_iter().take(planes).collect();
    let a_pl: Vec<Vec<u8>> = primes.iter().map(|f| (0..m * k).map(|_| (rng.next_u64() % (f.p as u64)) as u8).collect()).collect();
    let b_pl: Vec<Vec<u8>> = primes.iter().map(|f| (0..k * n).map(|_| (rng.next_u64() % (f.p as u64)) as u8).collect()).collect();

    for &r in rs {
        if m % r != 0 || k % r != 0 || n % r != 0 {
            continue;
        }
        let d = Dims { m, k, n, r };
        // The bench's "registered" weight is the B it generated; jobs mine its randomized form W S (weight_binding).
        let wtree = WeightTree::commit(k, n, r, &primes, &b_pl);
        let job = Job::commit(d, primes.clone(), a_pl.clone(), wtree.randomized_planes(&primes));
        // Target fixed before the first nonce (E[winners] = 4 per nonce); timings use nonce 1 of the same template.
        let tmpl = BlockTemplate {
            prev_hash: GENESIS_PARENT, height: 0, target: u64::MAX / ((planes * d.transcript_subtiles()) as u64 / 4).max(1),
            coinbase: [0x37; 32], tx_root: [0u8; 32],
        };
        let h = tmpl.header(1, job.root());

        let t_bare = min_ms(reps, || { let _ = par_map(planes, |t| bare_plane(&job, t)); });
        let t_hon_nh = min_ms(reps, || { let _ = par_map(planes, |t| mine_plane_honest(&job, &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, false)); });
        let t_hon_ts_p = min_ms(reps, || { let _ = par_map(planes, |t| mine_plane_honest(&job, &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true)); });
        let t_hon_ts_r = min_ms(reps, || { let _ = par_map(planes, |t| mine_plane_honest(&job, &h, t, TranscriptMode::RunningSum, DigestMode::TurboShake256, 0, true)); });
        let t_hon_arx = min_ms(reps, || { let _ = par_map(planes, |t| mine_plane_honest(&job, &h, t, TranscriptMode::ProductTile, DigestMode::ArxFold, 0, true)); });

        let t_zero = min_ms(reps, || { let _ = par_map(planes, |t| solve_plane_naive_zero(&d, &job.primes[t], &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0)); });
        let t_stk_nh = min_ms(reps, || { let _ = par_map(planes, |t| solve_plane_stacked_cheater(&d, &job.primes[t], &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, false)); });
        let t_stk_p = min_ms(reps, || { let _ = par_map(planes, |t| solve_plane_stacked_cheater(&d, &job.primes[t], &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true)); });
        let t_stk_r = min_ms(reps, || { let _ = par_map(planes, |t| solve_plane_stacked_cheater(&d, &job.primes[t], &h, t, TranscriptMode::RunningSum, DigestMode::TurboShake256, 0, true)); });

        let c_primes: Vec<Vec<u32>> = par_map(planes, |t| mine_plane_honest(&job, &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, false).0);
        let t_den = min_ms(reps, || { let _ = par_map(planes, |t| denoise_plane_honest(&job, &h, t, c_primes[t].clone())); });

        let (blk, nonces) = mine_block(&tmpl, &job, &wtree, DigestMode::TurboShake256);
        let pf = blk.proof.clone();
        let cbor = pf.to_deterministic_cbor();
        assert!(verify_block(&GENESIS_PARENT, None, tmpl.target, &blk, &d, &job.primes, DigestMode::TurboShake256, &wtree.record));
        let hb = tmpl.header(blk.eta, blk.root);
        let mut vtimes: Vec<f64> = (0..31).map(|_| ms(|| verify_winning_tile(&hb, &d, &job.primes, &pf, DigestMode::TurboShake256, tmpl.target)).1).collect();
        vtimes.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let t_ver = vtimes[vtimes.len() / 2];

        let ceff_p = t_hon_ts_p / t_stk_p;
        let ceff_r = t_hon_ts_r / t_stk_r;
        let ovh = (t_hon_ts_p / t_bare - 1.0) * 100.0;
        println!(
            "| {r} | {t_bare:.2} | {t_hon_nh:.2} | {t_hon_ts_p:.2} | {t_hon_ts_r:.2} | {t_hon_arx:.2} | {t_den:.2} | {t_zero:.2} | {t_stk_nh:.2} | {t_stk_p:.2} | {t_stk_r:.2} | {ceff_p:.3} | {ceff_r:.3} | {ovh:.1}% | {nonces} | {} | {t_ver:.3} |",
            cbor.len()
        );
    }
}

fn bench_e2e_tiers(quick: bool) {
    set_num_threads(0);
    println!("\n=== End-to-End Encrypted LLM Projections (Tier-1 6-Plane C_127^(7) RNS `ct x pub W` vs Tier-2 18-Plane `p61` RLWE) ===");
    let (bt1, k1, n1, r1) = if quick { (128, 256, 256, 64) } else { (1024, 1024, 3584, 128) };
    let mut rng = SplitMix64::new(901);
    let ctx1 = SubringPt6Ctx::new();
    let sk1 = keygen_pt6(&ctx1, &SeedSource::FixedForBenchmark(b"bench-pt6"));
    let x1: Vec<i8> = (0..bt1 * k1).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let w1: Vec<i8> = (0..k1 * n1).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let (ct1, t_enc1) = ms(|| SeededPt6ActCt::encrypt(&ctx1, &sk1, &x1, bt1, k1, &SeedSource::OsEntropy).expect("row cap"));
    let ((a_pl6, rpad1), t_exp1) = ms(|| ct1.expand_6planes(r1));
    let primes6 = ctx1.primes_vec();
    let w1_pl: Vec<Vec<u8>> = primes6.iter().map(|f| w1.iter().map(|&w| f.from_i64(w as i64) as u8).collect()).collect();
    let (job1, t_com1) = ms(|| Job::commit(Dims { m: rpad1, k: k1, n: n1, r: r1 }, primes6, a_pl6, w1_pl));
    // One job end to end (one nonce, then the denoise its output needs), on a template rather than a fixed sigma.
    let h1 = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: 0, coinbase: [0x81; 32], tx_root: [0u8; 32] }.header(1, job1.root());
    let (_, t_bare1) = ms(|| par_map(6, |t| bare_plane(&job1, t)));
    let (outs1, t_hon1) = ms(|| par_map(6, |t| solve_plane_honest(&job1, &h1, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true).0));
    // Settlement needs the exact integer product (a deployment mines three more planes for it, as the Qwen3.5
    // end-to-end does); here it is computed directly and checked against the six mined planes.
    let a_st1 = ct1.stacked_centered(rpad1);
    let x1_int = exact_int_gemm(&a_st1, &w1, rpad1, k1, n1);
    assert!(PRIMES6_PT.iter().zip(&outs1).all(|(&p, pl)| pl.iter().zip(&x1_int).all(|(&r, &x)| r as i128 == x.rem_euclid(p as i128))));
    let (settled1, t_set1) = ms(|| settle_integer_gemm(&a_st1, &w1, &x1_int, rpad1, k1, n1, Q_PT6 / 2, &job1.root()).expect("honest product settles"));
    let ((_, err1), t_dec1) = ms(|| ct1.decrypt_6planes(&ctx1, &sk1, &settled1, &w1).expect("own token"));
    assert!(err1 < DELTA_PT6 / 2);
    println!(
        "Tier-1 C_127^(7) 6-Plane (`ct x pub W`, {bt1}x{k1}x{n1}, r={r1}, rows_pad={rpad1}, sk_l1={}): WAN {:.2} MiB (vs {:.2} MiB unseeded, {:.2}x; W=0B!), enc {t_enc1:.1}ms, exp {t_exp1:.1}ms, com {t_com1:.1}ms, bare {t_bare1:.1}ms, solve {t_hon1:.1}ms ({:.1}%), settle {t_set1:.1}ms, dec {t_dec1:.1}ms, max_err={err1}/{}",
        sk1.l1_norm(), ct1.wan_bytes() as f64 / 1048576.0, ct1.unseeded_wan_bytes() as f64 / 1048576.0,
        ct1.unseeded_wan_bytes() as f64 / ct1.wan_bytes() as f64, (t_hon1 / t_bare1 - 1.0) * 100.0, DELTA_PT6 / 2
    );

    let (bt2, k2, n2, r2) = if quick { (128, 256, 256, 64) } else { (512, 1024, 1024, 128) };
    let ctx2 = RingCtx::new();
    let crt = Crt::new();
    let sk2 = keygen_filtered(&ctx2, &SeedSource::FixedForBenchmark(b"bench-rlwe"));
    let m2: Vec<i64> = (0..bt2 * k2).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let w2: Vec<i64> = (0..k2 * n2).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let (ct2, t_enc2) = ms(|| SeededActCt::encrypt(&ctx2, &sk2, &m2, bt2, k2, 1u64 << 30, &SeedSource::OsEntropy));
    let ((xq, rpad2), t_exp2) = ms(|| ct2.expand_stacked(r2));
    let wq: Vec<u64> = w2.iter().map(|&w| w.rem_euclid(P61 as i64) as u64).collect();
    let ((ap2, bp2), t_sl2) = ms(|| (slice_planes(&xq, &crt), slice_planes(&wq, &crt)));
    let (job2, t_com2) = ms(|| Job::commit(Dims { m: rpad2, k: k2, n: n2, r: r2 }, primes18(), ap2, bp2));
    // One job end to end (one nonce, then the denoise its output needs), on a template rather than a fixed sigma.
    let h2 = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: 0, coinbase: [0xa1; 32], tx_root: [0u8; 32] }.header(2, job2.root());
    let (_, t_bare2) = ms(|| par_map(NUM_PLANES, |t| bare_plane(&job2, t)));
    let (outs2, t_hon2) = ms(|| par_map(NUM_PLANES, |t| solve_plane_honest(&job2, &h2, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true).0));
    let (cq, t_crt2) = ms(|| crt_mod_p61(&outs2, &crt));
    let w2_i8: Vec<i8> = w2.iter().map(|&v| v as i8).collect();
    let (settled2, t_frv2) = ms(|| settle_gemm_mod_p61(&xq, &w2_i8, &cq, rpad2, k2, n2, &job2.root()));
    let settled2 = settled2.expect("honest product settles");
    let ((_, err2), t_dec2) = ms(|| ct2.decrypt(&ctx2, &sk2, &settled2, &w2_i8).expect("own token"));
    assert!(err2 < (1u64 << 29));
    println!(
        "Tier-2 C_127^(7) 18-Plane (`p61`, {bt2}x{k2}x{n2}, r={r2}, rows_pad={rpad2}, sk_l1={}): WAN {:.2} MiB (vs {:.2} MiB unseeded, {:.2}x), enc {t_enc2:.1}ms, exp {t_exp2:.1}ms, slice {t_sl2:.1}ms, com {t_com2:.1}ms, bare {t_bare2:.1}ms, solve {t_hon2:.1}ms ({:.1}%), CRT {t_crt2:.1}ms, Freivalds_Ext5 {t_frv2:.2}ms, dec {t_dec2:.1}ms",
        sk2.l1_norm, ct2.wan_bytes() as f64 / 1048576.0, ct2.unseeded_wan_bytes() as f64 / 1048576.0,
        ct2.unseeded_wan_bytes() as f64 / ct2.wan_bytes() as f64, (t_hon2 / t_bare2 - 1.0) * 100.0
    );
}

fn main() {
    let quick = std::env::args().any(|a| a == "quick");
    microbench();
    if quick {
        sweep_shape("Quick-Check", 256, 256, 256, &[32, 64, 128], 2, 0, 1);
    } else {
        // 1-thread P-core cache-hierarchy isolation (`Qwen3.5-0.8B` SwiGLU `1024 x 1024 x 3584`)
        sweep_shape("Qwen3.5-0.8B-1Core-Cache", 1024, 1024, 3584, &[32, 64, 128, 256], 1, 1, 3);
        // Full server multi-core Tier-1 (8-plane Ozaki-II `ct x pub W` & 6-plane RNS) & Tier-2 (18-plane `p61`)
        sweep_shape("Qwen3.5-0.8B-MultiCore-8Plane-OzakiCtPt", 1024, 1024, 3584, &[32, 64, 128, 256], 8, 0, 3);
        sweep_shape("Qwen3.5-0.8B-MultiCore-18Plane-CtCt", 1024, 1024, 3584, &[32, 64, 128, 256], 18, 0, 3);
        // `Qwen3-8B/32B` hidden projection (`2048 x 4096 x 4096`, 8-plane `ct x pub W`, r up to 512!)
        sweep_shape("Qwen3-8B-MultiCore-8Plane-OzakiCtPt", 2048, 4096, 4096, &[32, 64, 128, 256, 512], 8, 0, 1);
    }
    bench_e2e_tiers(quick);
}

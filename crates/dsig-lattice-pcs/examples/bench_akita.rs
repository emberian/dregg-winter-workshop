//! End-to-end benchmark of `dsig-lattice-pcs` at `N in {2^16, 2^20, 2^24}`:
//! measures wire proof size (`KiB`), setup/commit/prove/verify latencies (`ms`), and verifies
//! `< 64 KiB` proof size and `< 15 ms` verification across all scales!

use std::time::Instant;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::commit::{commit_bits_packed, commit_fp, commit_sparse_ones};
use dsig_lattice_pcs::params::{AkitaParams, COMMIT_WIRE_BYTES};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::verifier::verify_open;

fn main() {
    println!(
        "=== dsig-lattice-pcs Multi-Tier Akita + LaBRADOR Benchmark (Root Commit = {:.2} KiB) ===",
        COMMIT_WIRE_BYTES as f64 / 1024.0
    );
    println!(
        "{:<10} {:<18} {:>10} {:>11} {:>11} {:>11} {:>11}",
        "Scale N", "Column Kind", "Proof KiB", "Setup ms", "Commit ms", "Prove ms", "Verify ms"
    );
    println!("{}", "-".repeat(88));

    for &log_n in &[16usize, 20, 24] {
        let t_setup = Instant::now();
        let params = AkitaParams::setup(log_n, [0x42; 32]).unwrap();
        let setup_ms = t_setup.elapsed().as_secs_f64() * 1000.0;
        let n = params.shape.num_scalars();
        let mut rng = SplitMix64::new(1000 + log_n as u64);
        let point: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();

        // 1. Shout Sparse One-Hot (`d = 4` nonzero indicators across `N` entries!)
        let ones = [1usize, n / 7, n / 2 + 3, n - 5];
        let t_com = Instant::now();
        let st_sparse = commit_sparse_ones(&params, &ones, [0x11; 32]);
        let com_sparse_ms = t_com.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(st_sparse.tier1_muls, 0);
        assert_eq!(st_sparse.tier1_adds, 4);

        let t_prv = Instant::now();
        let mut p_tr = Transcript::new(b"bench-sparse");
        let (v_sp, pf_sp) = prove_open(&params, &st_sparse, &point, &mut p_tr);
        let prv_sparse_ms = t_prv.elapsed().as_secs_f64() * 1000.0;

        let t_vfy = Instant::now();
        let mut v_tr = Transcript::new(b"bench-sparse");
        verify_open(&params, &st_sparse.root, &point, v_sp, n as u128, &pf_sp, &mut v_tr).unwrap();
        let vfy_sparse_ms = t_vfy.elapsed().as_secs_f64() * 1000.0;
        let sp_kib = pf_sp.wire_bytes() as f64 / 1024.0;
        println!(
            "2^{:<8} {:<18} {:>9.2} {:>11.2} {:>11.3} {:>11.2} {:>11.2}",
            log_n, "Shout OneHot(d=4)", sp_kib, setup_ms, com_sparse_ms, prv_sparse_ms, vfy_sparse_ms
        );
        assert!(pf_sp.wire_bytes() < 64 * 1024, "proof >= 64 KiB at 2^{log_n}");
        assert!(vfy_sparse_ms < 15.0, "verify >= 15 ms at 2^{log_n}: {vfy_sparse_ms:.2} ms");

        // 2. Dense `{0, 1}` Bit Column
        let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
        let t_com_b = Instant::now();
        let st_bits = commit_bits_packed(&params, &words, [0x22; 32]);
        let com_bits_ms = t_com_b.elapsed().as_secs_f64() * 1000.0;

        let t_prv_b = Instant::now();
        let mut p_tr_b = Transcript::new(b"bench-bits");
        let (v_b, pf_b) = prove_open(&params, &st_bits, &point, &mut p_tr_b);
        let prv_bits_ms = t_prv_b.elapsed().as_secs_f64() * 1000.0;

        let t_vfy_b = Instant::now();
        let mut v_tr_b = Transcript::new(b"bench-bits");
        verify_open(&params, &st_bits.root, &point, v_b, n as u128, &pf_b, &mut v_tr_b).unwrap();
        let vfy_bits_ms = t_vfy_b.elapsed().as_secs_f64() * 1000.0;
        println!(
            "2^{:<8} {:<18} {:>9.2} {:>11.2} {:>11.3} {:>11.2} {:>11.2}",
            log_n, "Dense Bit {0,1}", pf_b.wire_bytes() as f64 / 1024.0, setup_ms, com_bits_ms, prv_bits_ms, vfy_bits_ms
        );
        assert!(pf_b.wire_bytes() < 64 * 1024);
        assert!(vfy_bits_ms < 15.0);

        // 3. General `Fp61` (`g_w = 4` signed base-`2^16` limbs) across all scales!
        {
            let evals: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
            let t_com_f = Instant::now();
            let st_fp = commit_fp(&params, &evals, [0x33; 32]);
            let com_fp_ms = t_com_f.elapsed().as_secs_f64() * 1000.0;

            let t_prv_f = Instant::now();
            let mut p_tr_f = Transcript::new(b"bench-fp");
            let (v_f, pf_f) = prove_open(&params, &st_fp, &point, &mut p_tr_f);
            let prv_fp_ms = t_prv_f.elapsed().as_secs_f64() * 1000.0;

            let max_sq = (n as u128) * (1u128 << 30);
            let t_vfy_f = Instant::now();
            let mut v_tr_f = Transcript::new(b"bench-fp");
            verify_open(&params, &st_fp.root, &point, v_f, max_sq, &pf_f, &mut v_tr_f).unwrap();
            let vfy_fp_ms = t_vfy_f.elapsed().as_secs_f64() * 1000.0;
            println!(
                "2^{:<8} {:<18} {:>9.2} {:>11.2} {:>11.3} {:>11.2} {:>11.2}",
                log_n, "General Fp61(4L)", pf_f.wire_bytes() as f64 / 1024.0, setup_ms, com_fp_ms, prv_fp_ms, vfy_fp_ms
            );
            assert!(pf_f.wire_bytes() < 64 * 1024);
            assert!(vfy_fp_ms < 15.0);
        }
    }
}

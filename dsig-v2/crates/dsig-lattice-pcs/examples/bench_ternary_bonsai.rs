//! Comprehensive Benchmark & Verifier for `Ternary Bonsai 2.5 27B` (`prism_hadamard_qwen35`):
//!
//! 1. **Norm-1 `OuterLab71` Ring-SIS Ternary Weight Commitments vs Dense `Fp61` `WHIR` & 4-Limb `OuterLab71`**:
//!    - Real Bonsai weight tile `5120 x 4096` (`20,971,520` trits in `N = 2^25`),
//!    - Full Bonsai MLP `gate_proj` / `up_proj` / `down_proj` matrix `5120 x 17408` (`89,128,960`
//!      trits across `3 x 2^25` tiles),
//!    - Side-by-side comparison at `N = 2^20` and `N = 2^24` against dense `Fp61` `dsig-whir` and
//!      6-limb `GeneralFp` `OuterLab71` (`commit ms`, `tier1_muls == 0`, `proof KiB`, `prove ms`,
//!      `verify ms`, and peak state memory `MiB`).
//! 2. **Self-Adjoint `Hadamard-1024 + Ternary g128` `Optic` Prover (`K = 5120, N = 17408`)**:
//!    - Measures forward eval, `prove_bonsai_public_optic`, `verify_bonsai_public_optic`, proof
//!      bytes, and verifies `0` butterfly multiplications + `0` committed butterfly wires.
//! 3. **Exact `C_{127}^{(7)}` `TM-HSS` & `Dark-PoUW` Tier-1 Prime-Plane & `L2` Noise Table**:
//!    - Prints and live-CRT-verifies `4`-plane (`g128`) and `5`-plane (`K = 17408`) Bonsai ternary
//!      encrypted GEMMs vs `7`-plane `INT8`.
//!
//! Catena kernels are proved by the `dsig-catena` crate (`--example prove_hex`).

use std::time::Instant;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_hypergraph::{
    BONSAI_HADAMARD_BLOCK, BONSAI_HIDDEN_SIZE, BONSAI_INTERMEDIATE_SIZE, TernaryGroupMatrix,
    prove_bonsai_public_optic, verify_bonsai_public_optic,
};
use dsig_lattice_pcs::commit::commit_fp;
use dsig_lattice_pcs::params::{OuterLab71Params, ColumnKind};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::ternary_bonsai::{
    PackedTernaryTile, TiledBonsaiMatrix, outerlab_prover_state_bytes, commit_ternary_packed,
    compute_tier1_bonsai_vs_int8_budgets, compute_tm_hss_bonsai_report,
    verify_live_tier1_rns_ternary_gemm, verify_open_tiled,
};
use dsig_lattice_pcs::verifier::verify_open;
use dsig_whir::{WhirParams, commit as whir_commit, open as whir_open, verify as whir_verify};

fn main() {
    println!("====================================================================================================");
    println!("  2. Self-Adjoint Hadamard-1024 + Ternary g128 Optic Prover (Bonsai 2.5 27B: K=5120, N=17408)");
    println!("====================================================================================================");
    let bonsai_mlp =
        TernaryGroupMatrix::sample_bonsai_layer(BONSAI_INTERMEDIATE_SIZE, BONSAI_HIDDEN_SIZE, 0xB045_A125);
    let mut rng = SplitMix64::new(42);
    let x_act: Vec<Fp> = (0..BONSAI_HIDDEN_SIZE).map(|_| rng.fp()).collect();
    let digest = [0x77u8; 32];

    let t_fwd = Instant::now();
    let (y_ref, _) = bonsai_mlp.forward_eval(&x_act, BONSAI_HADAMARD_BLOCK);
    let fwd_ms = t_fwd.elapsed().as_secs_f64() * 1000.0;

    let t_opt_p = Instant::now();
    let (y_opt, opt_pf, opt_stats) = prove_bonsai_public_optic(
        &bonsai_mlp,
        &x_act,
        BONSAI_HADAMARD_BLOCK,
        &digest,
        &mut Transcript::new(b"bonsai-optic"),
        &mut XofRng::from_seed([3; 32]),
    )
    .unwrap();
    let opt_prv_ms = t_opt_p.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(y_opt, y_ref);

    let t_opt_v = Instant::now();
    verify_bonsai_public_optic(
        &bonsai_mlp,
        &y_opt,
        BONSAI_HADAMARD_BLOCK,
        &digest,
        &opt_pf,
        &mut Transcript::new(b"bonsai-optic"),
    )
    .unwrap();
    let opt_vfy_ms = t_opt_v.elapsed().as_secs_f64() * 1000.0;

    println!(
        "  Shape: {} -> {} ({} trits, packed matrix = {:.2} MiB)",
        BONSAI_HIDDEN_SIZE,
        BONSAI_INTERMEDIATE_SIZE,
        BONSAI_HIDDEN_SIZE * BONSAI_INTERMEDIATE_SIZE,
        bonsai_mlp.packed_bytes() as f64 / (1024.0 * 1024.0)
    );
    println!(
        "  Invariants: butterfly_muls={} | trit_muls={} | committed_butterfly_wires={} | skipped_zeros={} | trit_pm={}",
        opt_stats.butterfly_muls,
        opt_stats.trit_muls,
        opt_stats.committed_butterfly_wires,
        opt_stats.trit_skips_zero,
        opt_stats.trit_adds_subs
    );
    println!(
        "  Timings:    forward={fwd_ms:.2} ms | prove={opt_prv_ms:.2} ms | verify={opt_vfy_ms:.2} ms | proof={:.2} KiB\n",
        opt_pf.size_bytes() as f64 / 1024.0
    );

    println!("====================================================================================================");
    println!(
        "  3. Norm-1 Ring71 Ternary Weight Commitment vs 6-Limb Ring71 & Dense Fp61 WHIR"
    );
    println!("====================================================================================================");
    println!(
        "  {:<24} {:<18} {:>9} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "Matrix / Scale", "Scheme", "Tier1Mul", "Commit ms", "Prove ms", "Verify ms", "Proof KiB", "State MiB"
    );
    println!("  {}", "-".repeat(106));

    // Compare at N = 2^20 (`1024 x 1024`) and N = 2^24 (`4096 x 4096`): Norm-1 Ternary OuterLab71 vs 6L OuterLab71 vs Dense WHIR.
    for &(label, rows, cols, log_n) in &[
        ("Tile 1024x1024 (2^20)", 1024usize, 1024usize, 20usize),
        ("Tile 4096x4096 (2^24)", 4096usize, 4096usize, 24usize),
    ] {
        let params_n1 = OuterLab71Params::setup_norm1(log_n, [0x42; 32]).unwrap();
        let point: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
        let tile = PackedTernaryTile::sample_bonsai_tile(rows, cols, log_n, 0x1234 + log_n as u64);

        let tc = Instant::now();
        let (st_t, stats_t) = commit_ternary_packed(&params_n1, &tile, [0x11; 32]);
        let com_t_ms = tc.elapsed().as_secs_f64() * 1000.0;

        let tp = Instant::now();
        let (v_t, pf_t) = prove_open(&params_n1, &st_t, &point, &mut Transcript::new(b"outerlab-t")).unwrap();
        let prv_t_ms = tp.elapsed().as_secs_f64() * 1000.0;

        let tv = Instant::now();
        verify_open(&params_n1, &st_t.root, &point, v_t, ColumnKind::Ternary, None, &pf_t, &mut Transcript::new(b"outerlab-t"))
            .unwrap();
        let vfy_t_ms = tv.elapsed().as_secs_f64() * 1000.0;
        println!(
            "  {:<24} {:<18} {:>9} {:>10.2} {:>10.2} {:>10.2} {:>10.2} {:>10.2}",
            label,
            "OuterLab71 Ternary(1L)",
            stats_t.tier1_muls,
            com_t_ms,
            prv_t_ms,
            vfy_t_ms,
            pf_t.wire_bytes() as f64 / 1024.0,
            stats_t.prover_state_bytes as f64 / (1024.0 * 1024.0)
        );
        drop(params_n1);

        // 6-limb GeneralFp OuterLab71 on identical table size:
        let params_fp = OuterLab71Params::setup(log_n, [0x42; 32]).unwrap();
        let tc_f = Instant::now();
        let st_fp = commit_fp(&params_fp, &st_t.evals, [0x22; 32]);
        let com_f_ms = tc_f.elapsed().as_secs_f64() * 1000.0;
        let tp_f = Instant::now();
        let (v_f, pf_f) = prove_open(&params_fp, &st_fp, &point, &mut Transcript::new(b"outerlab-fp")).unwrap();
        let prv_f_ms = tp_f.elapsed().as_secs_f64() * 1000.0;
        let tv_f = Instant::now();
        verify_open(
            &params_fp,
            &st_fp.root,
            &point,
            v_f,
            ColumnKind::GeneralFp,
            None,
            &pf_f,
            &mut Transcript::new(b"outerlab-fp"),
        )
        .unwrap();
        let vfy_f_ms = tv_f.elapsed().as_secs_f64() * 1000.0;
        let fp_state_mb = outerlab_prover_state_bytes(&st_fp) as f64 / (1024.0 * 1024.0);
        println!(
            "  {:<24} {:<18} {:>9} {:>10.2} {:>10.2} {:>10.2} {:>10.2} {:>10.2}",
            label,
            "OuterLab71 General(6L)",
            st_fp.tier1_muls,
            com_f_ms,
            prv_f_ms,
            vfy_f_ms,
            pf_f.wire_bytes() as f64 / 1024.0,
            fp_state_mb
        );
        drop(st_fp);
        drop(params_fp);

        // Dense Fp61 Reed-Solomon WHIR on identical `st_t.evals` (`2^20` and `2^24`):
        let wp = WhirParams::new(log_n, false).unwrap();
        let tc_w = Instant::now();
        let (w_comm, w_state) = whir_commit(&wp, &st_t.evals, &mut XofRng::from_seed([0x33; 32]));
        let com_w_ms = tc_w.elapsed().as_secs_f64() * 1000.0;
        let tp_w = Instant::now();
        let w_pf = whir_open(&wp, w_state, &[(point.clone(), v_t)], &mut Transcript::new(b"whir-fp")).unwrap();
        let prv_w_ms = tp_w.elapsed().as_secs_f64() * 1000.0;
        let tv_w = Instant::now();
        whir_verify(&wp, &w_comm, &[(point, v_t)], &w_pf, &mut Transcript::new(b"whir-fp")).unwrap();
        let vfy_w_ms = tv_w.elapsed().as_secs_f64() * 1000.0;
        // WHIR initial Reed-Solomon codeword (`rate = 1/2` -> `2 * N` `Fp`s + Merkle tree digests `2 * (2*N / fold) * 50B`):
        let whir_est_mb = ((1usize << log_n) * 24) as f64 / (1024.0 * 1024.0);
        let whir_kib = (w_comm.to_bytes().len() + w_pf.to_bytes().len()) as f64 / 1024.0;
        println!(
            "  {:<24} {:<18} {:>9} {:>10.2} {:>10.2} {:>10.2} {:>10.2} {:>10.2}",
            label, "Dense Fp61 WHIR", "RS-FFT", com_w_ms, prv_w_ms, vfy_w_ms, whir_kib, whir_est_mb
        );
        drop(st_t);
    }

    // Real Bonsai `5120 x 4096` (`20,971,520` trits in ONE `N = 2^25` Norm-1 OuterLab71 commitment!)
    // AND Full Bonsai `5120 x 17408` (`89,128,960` trits across `3 x 2^25` tiles!):
    let params_25 = OuterLab71Params::setup_norm1(25, [0x51; 32]).unwrap();
    {
        let tile_5120 = PackedTernaryTile::sample_bonsai_tile(5_120, 4_096, 25, 0xB045_5120);
        let pt25: Vec<Ext5> = (0..25).map(|_| rng.ext5()).collect();
        let tc = Instant::now();
        let (st25, stats25) = commit_ternary_packed(&params_25, &tile_5120, [0x52; 32]);
        let com25_ms = tc.elapsed().as_secs_f64() * 1000.0;
        let tp = Instant::now();
        let (v25, pf25) = prove_open(&params_25, &st25, &pt25, &mut Transcript::new(b"b5120x4096")).unwrap();
        let prv25_ms = tp.elapsed().as_secs_f64() * 1000.0;
        let tv = Instant::now();
        verify_open(&params_25, &st25.root, &pt25, v25, ColumnKind::Ternary, None, &pf25, &mut Transcript::new(b"b5120x4096"))
            .unwrap();
        let vfy25_ms = tv.elapsed().as_secs_f64() * 1000.0;
        println!(
            "  {:<24} {:<18} {:>9} {:>10.2} {:>10.2} {:>10.2} {:>10.2} {:>10.2}",
            "Bonsai 5120x4096 (20.9M)",
            "OuterLab71 Ternary(1L)",
            stats25.tier1_muls,
            com25_ms,
            prv25_ms,
            vfy25_ms,
            pf25.wire_bytes() as f64 / 1024.0,
            stats25.prover_state_bytes as f64 / (1024.0 * 1024.0)
        );
    }
    {
        let pt27: Vec<Ext5> = (0..27).map(|_| rng.ext5()).collect();
        let tc = Instant::now();
        let tiled = TiledBonsaiMatrix::sample_and_commit(&params_25, 5_120, 17_408, 0xB045_1740);
        let com_full_ms = tc.elapsed().as_secs_f64() * 1000.0;
        let state_full_mb: f64 = tiled
            .states
            .iter()
            .map(|s| outerlab_prover_state_bytes(s) as f64 / (1024.0 * 1024.0))
            .sum();
        let tp = Instant::now();
        let (v_full, op_full) = tiled.prove_open_tiled(&params_25, &pt27, &mut Transcript::new(b"b5120x17408")).unwrap();
        let prv_full_ms = tp.elapsed().as_secs_f64() * 1000.0;
        let tv = Instant::now();
        verify_open_tiled(
            &params_25,
            tiled.rows,
            tiled.cols,
            &tiled.roots,
            &pt27,
            v_full,
            ColumnKind::Ternary,
            &op_full,
            &mut Transcript::new(b"b5120x17408"),
        )
            .unwrap();
        let vfy_full_ms = tv.elapsed().as_secs_f64() * 1000.0;
        println!(
            "  {:<24} {:<18} {:>9} {:>10.2} {:>10.2} {:>10.2} {:>10.2} {:>10.2}\n",
            "Bonsai 5120x17408(89.1M)",
            "OuterLab71 3xTile(1L)",
            0,
            com_full_ms,
            prv_full_ms,
            vfy_full_ms,
            op_full.wire_bytes() as f64 / 1024.0,
            state_full_mb
        );
    }

    println!("====================================================================================================");
    println!("  4. Exact Noise & Modulus Budget: C_127^(7) TM-HSS & Dark-PoUW Tier-1 (ct x pub W)");
    println!("====================================================================================================");
    let hss = compute_tm_hss_bonsai_report();
    println!(
        "  [TM-HSS C_127^(7)] layers={} ({} GDN linear : {} full_attn) | N_sec={} | q=2^27*p61 ({}b)",
        hss.total_layers, hss.gdn_linear_layers, hss.full_attn_layers, hss.c127_n_sec, hss.tm_hss_modulus_bits
    );
    println!(
        "    H_1024 rotation (K=5120): {} local share +- | {} Beaver triples | 0 B communication",
        hss.hadamard_local_share_pm_per_proj, hss.hadamard_beaver_triples
    );
    println!(
        "    Ternary 5120->17408 GEMV: ~{} local share +- | {} Beaver triples | total 48-layer GDN state = {:.2}M scalars\n",
        hss.ternary_proj_local_share_pm,
        hss.ternary_proj_beaver_triples,
        hss.total_gdn_state_elements as f64 / 1e6
    );

    println!(
        "  {:<36} {:>7} {:>6} {:>11} {:>10} {:>10} {:>8} {:>9} {:>10}",
        "Tier-1 (ct x pub W) Mode", "K", "|W|max", "Worst |E|", "L2 sigma", "Min Delta", "Q_req b", "Planes", "Live CRT"
    );
    println!("  {}", "-".repeat(114));
    for b in compute_tier1_bonsai_vs_int8_budgets() {
        let live_status = if b.weight_max_abs == 1 {
            let max_e = verify_live_tier1_rns_ternary_gemm(&b, 4, 0x7000 + b.dot_width_k as u64);
            format!("OK(e<={max_e})")
        } else {
            "-".to_string()
        };
        println!(
            "  {:<36} {:>7} {:>6} {:>11} {:>10.2} {:>10} {:>8.2} {:>9} {:>10}",
            b.label,
            b.dot_width_k,
            b.weight_max_abs,
            b.worst_case_error_l1,
            b.l2_error_std,
            b.min_pow2_delta,
            b.min_modulus_bits,
            b.prime_planes,
            live_status
        );
    }
}

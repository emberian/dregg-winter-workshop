//! Benchmarks for:
//! 1. Row-Interleaved Prefix `BinPcs` (`L = 36`, `L = 45`, `L = 64` vs monolithic `BinPcs` at `2^27`, `Qrom128`),
//! 2. Zero-Overhead Tensor `ZODA` fused with `BinPcs` (`Das80`, `Das128`, `Qrom128`), and
//! 3. Exact-Extent Width-2 ROBP (`IntervalRobpW2`, 35 exact non-power-of-two segments vs 437 binary-digit pieces).

use std::time::Instant;

use dsig_binfield::ext::BinExt;
use dsig_binfield::gf64::GF2_64;
use dsig_binfield::pcs::{self, BinPcsParams, BinTarget};
use dsig_binfield::pcs_prefix::{
    PrefixBinPcs, commit_prefix, commit_prefix_streaming_bounded, open_prefix, verify_prefix,
};
use dsig_binfield::poly::{mle_eval_bits, mle_eval_gf64};
use dsig_binfield::robp::{ExactIntervalTilingOracle, WeightedIntervalSegment};
use dsig_binfield::transcript::BinTranscript;
use dsig_binfield::zoda::{
    TensorZodaPlan, ZodaRadiusMode, ZodaSecurityTarget, commit_zoda, open_zoda_mle,
    reconstruct_from_rows, sample_zoda_das, verify_zoda_mle, verify_zoda_sample,
};
use dsig_field::rng::SplitMix64;

fn rand_ext(rng: &mut SplitMix64) -> BinExt {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

fn bench_prefix_binpcs() {
    println!("=== 1. Row-Interleaved Prefix BinPcs at 2^27 bits (Qrom128) ===");
    let mut rng = SplitMix64::new(0xB3EC_0027);
    let bit_vars = 27usize;
    let shipped_qrom = BinPcsParams::for_target(bit_vars, BinTarget::Qrom128).unwrap();
    // 64-row (`f0 = 6`, `folds = [6, 3, 3]`, `final_vars = 9`, `rate = 1/8`, `pow_bits = 0`)
    // canonical `Qrom128` shape so `L = 36` (`75.5M` bits, `tree 13`) and `L = 45` (`94.4M` bits,
    // `vp_c22`) compare directly against `L = 64` (`2^27` bits) with deterministic timing and full
    // `Qrom128` (`qrom_bits >= 128.0`) soundness preserved!
    let qrom_64rows = BinPcsParams::new_with_schedule(
        bit_vars,
        3,
        vec![6, 3, 3],
        9,
        BinTarget::Qrom128,
        0,
    )
    .unwrap();
    println!(
        "Shipped Qrom128 n=27: rate=1/{}, folds={:?}, final_vars={}, queries={}, pow_bits={}, qrom_bits={:.2}",
        1 << shipped_qrom.log_inv_rate,
        shipped_qrom.fold_schedule,
        shipped_qrom.final_vars,
        shipped_qrom.queries,
        shipped_qrom.pow_bits,
        shipped_qrom.qrom_bits
    );
    println!(
        "Qrom128 64-row n=27:  rate=1/{}, folds={:?}, final_vars={}, queries={}, pow_bits=0, qrom_bits={:.2}",
        1 << qrom_64rows.log_inv_rate,
        qrom_64rows.fold_schedule,
        qrom_64rows.final_vars,
        qrom_64rows.queries,
        qrom_64rows.qrom_bits
    );

    let rw = 1usize << (qrom_64rows.word_vars - qrom_64rows.fold_schedule[0]); // 2^15 = 32,768 words/row
    let full_words: Vec<u64> = (0..(1usize << qrom_64rows.word_vars))
        .map(|_| rng.next_u64())
        .collect();
    let z: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();

    // Baseline: monolithic `BinPcs` at 2^27 (`qrom_64rows`).
    let claim_full = vec![(z.clone(), mle_eval_bits(&full_words, &z))];
    let t0 = Instant::now();
    let (mono_comm, mono_state) = pcs::commit(&qrom_64rows, &full_words);
    let mono_commit_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t0 = Instant::now();
    let mono_proof = pcs::open(&qrom_64rows, &mono_state, &claim_full, &mut BinTranscript::new(b"bench-mono")).unwrap();
    let mono_open_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t0 = Instant::now();
    pcs::verify(&qrom_64rows, &mono_comm, &claim_full, &mono_proof, &mut BinTranscript::new(b"bench-mono")).unwrap();
    let mono_verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    let mono_s0_bytes = mono_proof.openings[0].base_fibers.len() * 8;
    let mono_total_bytes = mono_proof.to_bytes().len();
    drop(mono_state);
    println!(
        "Monolithic BinPcs (2^27, 64 rows): commit={mono_commit_ms:.2} ms, open={mono_open_ms:.2} ms, verify={mono_verify_ms:.2} ms, stage0_fibers={mono_s0_bytes} B, proof={mono_total_bytes} B"
    );

    // PrefixBinPcs for L = 64 (full 2^27), L = 45 (94.4M bits, vp_c22), L = 36 (75.5M bits, tree 13).
    let mut base_commit_64 = 0.0f64;
    let mut base_open_64 = 0.0f64;
    for &(label, live_rows) in &[("full 2^27", 64usize), ("vp_c22", 45usize), ("tree 13", 36usize)] {
        let plan = PrefixBinPcs::new(qrom_64rows.clone(), live_rows).unwrap();
        let live_words = &full_words[..live_rows * rw];
        let mut padded = vec![0u64; full_words.len()];
        padded[..live_words.len()].copy_from_slice(live_words);
        let claims = vec![(z.clone(), mle_eval_bits(&padded, &z))];

        // Warmup + best-of-3 measurement.
        let mut best_commit = f64::INFINITY;
        let mut best_open = f64::INFINITY;
        let mut best_verify = f64::INFINITY;
        let mut s0_bytes = 0usize;
        let mut total_bytes = 0usize;
        for _ in 0..3 {
            let t0 = Instant::now();
            let (comm, state) = commit_prefix(&plan, live_words).unwrap();
            let cm = t0.elapsed().as_secs_f64() * 1e3;
            let t0 = Instant::now();
            let proof = open_prefix(&state, &claims, &mut BinTranscript::new(b"bench-prf")).unwrap();
            let om = t0.elapsed().as_secs_f64() * 1e3;
            let t0 = Instant::now();
            verify_prefix(&plan, &comm, &claims, &proof, &mut BinTranscript::new(b"bench-prf")).unwrap();
            let vm = t0.elapsed().as_secs_f64() * 1e3;
            best_commit = best_commit.min(cm);
            best_open = best_open.min(om);
            best_verify = best_verify.min(vm);
            s0_bytes = proof.stage0_fiber_bytes();
            total_bytes = proof.byte_len();
        }
        if live_rows == 64 {
            base_commit_64 = best_commit;
            base_open_64 = best_open;
        }
        let bits_m = (live_rows as f64) * ((rw * 64) as f64) / 1e6;
        println!(
            "PrefixBinPcs L={live_rows:>2} ({label:<9}, {bits_m:>5.2}M bits): commit={best_commit:>6.2} ms ({:.2}x vs L=64, {:.2}x vs mono), open={best_open:>6.2} ms ({:.2}x vs L=64, {:.2}x vs mono), verify={best_verify:.2} ms, stage0_fibers={s0_bytes} B ({:.1}%), proof={total_bytes} B",
            base_commit_64 / best_commit,
            mono_commit_ms / best_commit,
            base_open_64 / best_open,
            mono_open_ms / best_open,
            100.0 * (s0_bytes as f64) / (mono_s0_bytes as f64)
        );
    }

    // Bounded-RAM streaming commit parity check on L = 36 at strip_bits = 14 (~3.5 MiB sponge RAM).
    let plan36 = PrefixBinPcs::new(qrom_64rows, 36).unwrap();
    let live36 = &full_words[..36 * rw];
    let (comm36, _) = commit_prefix(&plan36, live36).unwrap();
    let t0 = Instant::now();
    let stream36 = commit_prefix_streaming_bounded(&plan36, |r| live36[r * rw..(r + 1) * rw].to_vec(), 14).unwrap();
    let stream_ms = t0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(comm36, stream36);
    println!("PrefixBinPcs L=36 bounded streaming commit (strip_bits=14, ~3.5 MiB sponge RAM): {stream_ms:.2} ms (root bit-identical)");
}

fn bench_tensor_zoda() {
    println!("\n=== 2. Zero-Overhead Tensor ZODA Fused With BinPcs ===");
    let mut rng = SplitMix64::new(0x20DA_BEEF);
    // 1 MiB state-diff matrix = 131,072 GF2_64 words = 2^8 rows x 2^9 cols (`256 x 512`).
    let row_vars = 8usize;
    let col_vars = 9usize;
    let data: Vec<GF2_64> = (0..(1usize << (row_vars + col_vars)))
        .map(|_| GF2_64(rng.next_u64()))
        .collect();
    let r_row: Vec<BinExt> = (0..row_vars).map(|_| rand_ext(&mut rng)).collect();
    let r_col: Vec<BinExt> = (0..col_vars).map(|_| rand_ext(&mut rng)).collect();
    let flat_pt = [r_col.as_slice(), r_row.as_slice()].concat();
    let expected_mle = mle_eval_gf64(&data, &flat_pt);

    for &(name, target, radius, rate_r, pow) in &[
        ("Das80  (d/3, rate 1/4)", ZodaSecurityTarget::Das80, ZodaRadiusMode::GeneralCodeThird, 2usize, 0u32),
        ("Das128 (d/3, rate 1/4)", ZodaSecurityTarget::Das128, ZodaRadiusMode::GeneralCodeThird, 2usize, 0u32),
        ("Das80  (d/2, rate 1/4)", ZodaSecurityTarget::Das80, ZodaRadiusMode::ReedSolomonHalf, 2usize, 0u32),
        ("Qrom128(d/3, rate 1/4)", ZodaSecurityTarget::Qrom128, ZodaRadiusMode::GeneralCodeThird, 2usize, 0u32),
        ("Qrom128(d/2, rate 1/8)", ZodaSecurityTarget::Qrom128, ZodaRadiusMode::ReedSolomonHalf, 3usize, 0u32),
    ] {
        let plan = TensorZodaPlan::with_options(row_vars, col_vars, rate_r, rate_r, target, radius, pow).unwrap();
        let t0 = Instant::now();
        let (com, state) = commit_zoda(&plan, &data).unwrap();
        let commit_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t0 = Instant::now();
        let (das_pf, das_eval) = sample_zoda_das(&state, &mut BinTranscript::new(b"zoda-bench-das")).unwrap();
        let sample_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t0 = Instant::now();
        let das_v = verify_zoda_sample(&plan, &com, &das_pf, &mut BinTranscript::new(b"zoda-bench-das")).unwrap();
        let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
        assert_eq!(das_eval, das_v);

        let t0 = Instant::now();
        let (mle_pf, mle_open) = open_zoda_mle(&state, &r_row, &r_col, &mut BinTranscript::new(b"zoda-bench-mle")).unwrap();
        let mle_open_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t0 = Instant::now();
        let mle_v = verify_zoda_mle(&plan, &com, &r_row, &r_col, &mle_pf, &mut BinTranscript::new(b"zoda-bench-mle")).unwrap();
        let mle_verify_ms = t0.elapsed().as_secs_f64() * 1e3;
        assert_eq!(mle_open, expected_mle);
        assert_eq!(mle_v, expected_mle);

        println!(
            "ZODA 1 MiB [{name}]: |S|={}, bits={:.2}, com={} B, commit={commit_ms:.2} ms, das_sample={sample_ms:.2} ms, das_verify={verify_ms:.2} ms, mle_open={mle_open_ms:.2} ms, mle_verify={mle_verify_ms:.2} ms, proof={:.1} KiB",
            plan.sample_rows,
            plan.soundness_bits,
            com.to_bytes().len(),
            (mle_pf.byte_len() as f64) / 1024.0
        );
    }

    // Measure erasure reconstruction on 64x64 matrix (32 KiB) from arbitrary non-contiguous rows.
    let small_plan = TensorZodaPlan::new(6, 6, 2, 2, ZodaSecurityTarget::Das80).unwrap();
    let small_data: Vec<GF2_64> = (0..4096).map(|_| GF2_64(rng.next_u64())).collect();
    let (_, small_state) = commit_zoda(&small_plan, &small_data).unwrap();
    let shares: Vec<(usize, Vec<GF2_64>)> = (0..64).map(|i| (3 * i + 5, small_state.x_row(3 * i + 5).to_vec())).collect();
    let t0 = Instant::now();
    let rec = reconstruct_from_rows(&small_plan, &shares).unwrap();
    let rec_ms = t0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(rec, small_data);
    println!("ZODA 64x64 non-contiguous erasure reconstruction (64 of 256 rows): {rec_ms:.2} ms (exact match)");
}

fn bench_interval_robp() {
    println!("\n=== 3. Exact-Extent Width-2 ROBP (`IntervalRobpW2`, vp_c22 35-segment shape) ===");
    let mut rng = SplitMix64::new(0x524F_4250_BEEF);
    let m_w = 21usize;
    let base_lengths: [u128; 35] = [
        127_311, 93_417, 81_913, 74_209, 69_103, 63_779, 58_911,
        54_323, 49_871, 47_129, 44_617, 41_903, 39_821, 37_509,
        35_117, 33_409, 31_883, 29_719, 28_111, 26_407, 25_013,
        23_773, 22_307, 21_191, 19_889, 18_713, 17_449, 16_381,
        15_227, 14_107, 12_983, 11_777, 10_613, 9_511, 8_235,
    ];
    let mut cursor = 0u128;
    let mut segments = Vec::with_capacity(35);
    for &len in &base_lengths {
        segments.push(WeightedIntervalSegment::new(m_w, cursor, cursor + len, rand_ext(&mut rng)));
        cursor += len;
    }
    let oracle = ExactIntervalTilingOracle::new(m_w, segments);
    let block_pieces = oracle.binary_block_piece_count();
    println!(
        "35 exact segments covering {cursor} words ({:.2}M bits) -> binary-digit Cover::Block count = {block_pieces} ({:.2}x reduction!)",
        (cursor as f64 * 64.0) / 1e6,
        (block_pieces as f64) / 35.0
    );

    let z: Vec<BinExt> = (0..m_w).map(|_| rand_ext(&mut rng)).collect();
    let iters = 1000usize;
    let t0 = Instant::now();
    let mut acc = BinExt::ZERO;
    for _ in 0..iters {
        acc ^= oracle.eval(&z);
    }
    let eval_us = t0.elapsed().as_secs_f64() * 1e6 / (iters as f64);
    println!("IntervalRobpW2 35-segment exact eval: {eval_us:.2} us/eval (sink={:?})", acc.0[0].0 & 1);

    for k in [16usize, 120usize] {
        let pts: Vec<Vec<BinExt>> = (0..k).map(|_| (0..m_w).map(|_| rand_ext(&mut rng)).collect()).collect();
        let pt_refs: Vec<&[BinExt]> = pts.iter().map(Vec::as_slice).collect();
        let vals: Vec<BinExt> = pt_refs.iter().map(|pt| oracle.eval(pt)).collect();
        let alphas: Vec<BinExt> = (0..k).map(|_| rand_ext(&mut rng)).collect();
        let claims: Vec<(&[BinExt], BinExt)> = pt_refs.iter().copied().zip(vals.iter().copied()).collect();

        let t0 = Instant::now();
        let (proof, _) = oracle.prove_fold_sumcheck(&pt_refs, &alphas, &mut BinTranscript::new(b"robp-bench"));
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

        let seg_digest = oracle.segments_digest();
        let t0 = Instant::now();
        let (r_star, folded_val) = ExactIntervalTilingOracle::verify_fold_sumcheck(
            m_w,
            &seg_digest,
            &claims,
            &alphas,
            &proof,
            &mut BinTranscript::new(b"robp-bench"),
        )
        .unwrap();
        let verify_us = t0.elapsed().as_secs_f64() * 1e6;

        let t0 = Instant::now();
        oracle.decide(&r_star, folded_val).unwrap();
        let decide_us = t0.elapsed().as_secs_f64() * 1e6;

        println!(
            "Lemma 4.6 fold (k={k:>3} claims, 35 segments, m_w=21): prove={prove_ms:.3} ms, verify={verify_us:.1} us, decide={decide_us:.1} us"
        );
    }
}

fn main() {
    bench_prefix_binpcs();
    bench_tensor_zoda();
    bench_interval_robp();
}

//! Isolated paid projection control. Same operands, two distinct guarantees.
//! See compute-reuse.md. No model file, private prompt or ledger required.
use bonsai_model::{
    fast_lm_head::{apply_gguf_fp32_rows_fast, GgufWeightQuant, GgufWeightView},
    four_russians_sumcheck::*,
};
use std::{hint::black_box, time::Instant};
type Packed = PackedFourRussiansTernary;

fn timed<T>(f: impl FnOnce() -> T) -> (T, u128) {
    let t = Instant::now();
    let result = black_box(f());
    (result, t.elapsed().as_micros())
}
fn median<T>(mut f: impl FnMut() -> T) -> u128 {
    let mut times = [0u128; 7];
    for t in &mut times {
        *t = timed(&mut f).1;
    }
    times.sort_unstable();
    times[3]
}
fn tr() -> FourRussiansTranscript {
    FourRussiansTranscript::new(b"dregg/compute-reuse/v1")
}
fn run(n: usize, k: usize) {
    // Deterministic bytes are only for the arithmetic fixture. The opening
    // uses the proving library's normal randomness.
    let mut s = 329380947213u64;
    let mut draw = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s as u8
    };
    let mut raw = vec![0u8; 28 * n * (k / 128)];
    for block in raw.chunks_exact_mut(28) {
        for b in &mut block[..26] {
            *b = draw();
        }
        block[26..].copy_from_slice(&(0x2400u16 + draw() as u16).to_le_bytes());
    }
    let wide = std::env::args().any(|arg| arg == "--ten-bit");
    let mut activation = || {
        if wide {
            i64::from(u16::from_le_bytes([draw(), draw()]) % 1023) - 511
        } else {
            i64::from(draw() % 255) - 127
        }
    };
    let weight = GgufWeightView {
        name: "fixture",
        n,
        k,
        quant: GgufWeightQuant::Ptq1_0,
        raw_blocks: &raw,
    };
    let pack = || Packed::from_ptq1_0_blocks(n, k, black_box(&raw)).unwrap();
    let (w, pack_us) = timed(pack);
    // Bound the head control to the local operation. No extrapolation from
    // one tile to a proof about the entire language-model head.
    if n == 248_320 {
        let x: Vec<_> = (0..k).map(|_| activation()).collect();
        let y = w.cleartext_gemm_i128(&x, 1);
        assert_eq!(y.len(), n);
        assert!(y
            .iter()
            .all(|&v| i128::from(fp_to_centered_i64(fp_from_i128(v))) == v));
        let warm = median(|| w.cleartext_gemm_i128(black_box(&x), 1));
        let repack = median(|| pack().cleartext_gemm_i128(black_box(&x), 1));
        println!("head control: {n}x{k} 1 row, {pack_us} us pack, {warm} us local, {repack} us repack and local");
        return;
    }
    let (commit, commit_us) = timed(|| w.commitment());
    let mut scales = ScaleTables::new();
    scales.insert_from_packed(&w).unwrap();
    for rows in [1, 8] {
        let x: Vec<i64> = (0..k * rows).map(|_| activation()).collect();
        let x_fp: Vec<_> = x.iter().copied().map(fp_from_i64).collect();
        let x_f32: Vec<_> = x.iter().map(|&v| v as f32).collect();
        let local = || w.cleartext_gemm_i128(black_box(&x), rows);
        let y = local();
        let y_fp: Vec<_> = y.iter().copied().map(fp_from_i128).collect();
        assert!(y
            .iter()
            .zip(&y_fp)
            .all(|(&a, &b)| a == i128::from(fp_to_centered_i64(b))));
        let mut prover = tr();
        let (mut proof, prove_us) = timed(|| {
            prove_matmul_sumcheck_for_replay(&mut prover, &w, commit, &x_fp, y_fp, rows).unwrap()
        });
        assert!(proof.x_vec.is_empty() && !proof.ships_scale_table());
        let opening_bytes = proof.weight_opening.wire_bytes();
        proof.x_vec = x_fp.clone();
        let check = |p: &FourRussiansMatMulProof| {
            let mut verifier = tr();
            p.weight_commit == commit
                && p.t_tok == rows
                && p.x_vec == x_fp
                && verify_matmul_sumcheck_transcript_with_scales(&mut verifier, p, Some(&scales))
                    .is_ok()
                && verifier.digest() == prover.digest()
        };
        assert!(check(&proof));
        let verify_us = median(|| assert!(check(black_box(&proof))));
        let (_, r2, r3) =
            verify_matmul_sumcheck_transcript_with_scales(&mut tr(), &proof, Some(&scales))
                .unwrap();
        let eval_us =
            median(|| assert_eq!(eval_w_mle_point(black_box(&w), &r2, &r3), proof.eval_w));
        let local_us = median(local);
        let repack_us = median(|| pack().cleartext_gemm_i128(&x, rows));
        let fp32_us =
            median(|| apply_gguf_fp32_rows_fast(&weight, black_box(&x_f32), rows).unwrap());
        proof.x_vec[0] += fp_from_i64(1);
        assert!(!check(&proof));
        proof.x_vec[0] = x_fp[0];
        proof.y_vec[0] += fp_from_i64(1);
        assert!(!check(&proof));
        println!("{n}x{k} {rows} {pack_us} {commit_us} {prove_us} {opening_bytes} {verify_us} {local_us} {eval_us} {repack_us} {fp32_us}");
    }
}
fn main() {
    dark_3pc_core::par::set_num_threads(2);
    println!("shape rows pack_us commit_us prove_us opening_bytes verify_us local_us eval_us repack_gemm_us fp32_us");
    for (n, k) in [(1024, 256), (6144, 2048)] {
        run(n, k);
    }
    if std::env::args().any(|s| s == "--head-control") {
        run(248_320, 2048);
    }
}

//! End-to-end Semantic zkVM benchmark for verified angelic `@witness` certificates
//! (`u256_add`, `u256_mod_witness`, `@farkas_cert`, `@merkle_verify` over `@blake3` & `@sha256`),
//! with live CakeML Target A (`CAKE_BIN`) native x86-64 dual-target cross-checking and
//! `panzk-voleith` `Params::qrom_s()` (128.66-bit post-quantum QROM ZK) prove/verify timings.

use std::time::Instant;

use panzk_voleith::Params;
use panzk_zkvm::angelic_cert::{
    FarkasCertGlue, MerkleVerifyGlue, U256AddGlue, U256ModWitnessGlue, compute_merkle_root,
    u256_add, u256_mul_u64,
};
use panzk_zkvm::app_glue::HashCoproc;
use panzk_zkvm::target_a::TargetACompiler;

fn main() {
    let params = Params::qrom_s();
    let compiler = TargetACompiler::from_env();
    let work_dir = std::env::temp_dir().join(format!("panzk_angelic_bench_{}", std::process::id()));

    println!(
        "{:<24} {:>8} {:>8} {:>9} {:>9} {:>9} {:>12}",
        "Workload", "Rows", "Claims", "Prove ms", "Verify ms", "Proof B", "Target A"
    );
    println!("{}", "-".repeat(86));

    // 1. `u256_add`
    {
        let glue = U256AddGlue::build().unwrap();
        let a = [u64::MAX, u64::MAX, 0x1122_3344_5566_7788, u64::MAX];
        let b = [42, 0, 0xFFEEDD00_11223344, 0];
        let (sum, carry) = u256_add(a, b);
        let (pub_in, wit) = glue.inputs_and_witness(a, b, sum, carry);
        let tp = Instant::now();
        let proof = glue.compiled.prove(&params, &pub_in, &wit, [1; 32]).unwrap();
        let prove_ms = tp.elapsed().as_secs_f64() * 1e3;
        let tv = Instant::now();
        glue.compiled.verify(&params, &pub_in, &proof).unwrap();
        let verify_ms = tv.elapsed().as_secs_f64() * 1e3;
        let bytes = glue.compiled.proof_bytes(&params, &pub_in, &proof).unwrap();
        let ta = if let Some(ref c) = compiler {
            let bin = c.compile_u256_add(&work_dir).unwrap();
            let mut heap = Vec::with_capacity(13);
            heap.extend_from_slice(&a);
            heap.extend_from_slice(&b);
            heap.extend_from_slice(&sum);
            heap.push(u64::from(carry));
            let out = bin.run(&heap).unwrap();
            assert_eq!(out.result_word, 0);
            assert_eq!(&out.out_words[0..4], &sum);
            assert_eq!(out.out_words[4], u64::from(carry));
            format!("match ({}B)", bin.binary_bytes)
        } else {
            "n/a".into()
        };
        let st = glue.compiled.stats();
        println!(
            "{:<24} {:>8} {:>8} {:>9.2} {:>9.2} {:>9} {:>12}",
            "u256_add", st.total_rows, st.claims, prove_ms, verify_ms, bytes, ta
        );
    }

    // 2. `u256_mod_witness`
    {
        let glue = U256ModWitnessGlue::build().unwrap();
        let m = [0xFFFF_FFFF_FFFF_FFED, u64::MAX, u64::MAX, 0x1FFF_FFFF_FFFF_FFFF];
        let q = 3u64;
        let r = [0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0, 7, 1];
        let prod = u256_mul_u64(m, q).unwrap();
        let (x, c) = u256_add(prod, r);
        assert!(!c);
        let (pub_in, wit) = glue.inputs_and_witness(x, m, q, r);
        let tp = Instant::now();
        let proof = glue.compiled.prove(&params, &pub_in, &wit, [2; 32]).unwrap();
        let prove_ms = tp.elapsed().as_secs_f64() * 1e3;
        let tv = Instant::now();
        glue.compiled.verify(&params, &pub_in, &proof).unwrap();
        let verify_ms = tv.elapsed().as_secs_f64() * 1e3;
        let bytes = glue.compiled.proof_bytes(&params, &pub_in, &proof).unwrap();
        let st = glue.compiled.stats();
        println!(
            "{:<24} {:>8} {:>8} {:>9.2} {:>9.2} {:>9} {:>12}",
            "u256_mod_witness", st.total_rows, st.claims, prove_ms, verify_ms, bytes, "verified"
        );
    }

    // 3. `@farkas_cert` (6x4 infeasible linear system)
    {
        // x0 + x1 + x2 + x3 <= 2, -x0 <= -1, -x1 <= -1, -x2 <= -1, -x3 <= -1, x0 - x0 <= 0
        // y = [1, 1, 1, 1, 1, 0] -> y^T A = [0,0,0,0], y^T b = 2 - 4 = -2 < 0.
        let a = vec![
            vec![1, 1, 1, 1],
            vec![-1, 0, 0, 0],
            vec![0, -1, 0, 0],
            vec![0, 0, -1, 0],
            vec![0, 0, 0, -1],
            vec![2, -2, 0, 0],
        ];
        let b = vec![2, -1, -1, -1, -1, 5];
        let y = [1u64, 1, 1, 1, 1, 0];
        let glue = FarkasCertGlue::build(a.clone(), b.clone()).unwrap();
        let (pub_in, wit) = glue.inputs_and_witness(&y).unwrap();
        let tp = Instant::now();
        let proof = glue.compiled.prove(&params, &pub_in, &wit, [3; 32]).unwrap();
        let prove_ms = tp.elapsed().as_secs_f64() * 1e3;
        let tv = Instant::now();
        glue.compiled.verify(&params, &pub_in, &proof).unwrap();
        let verify_ms = tv.elapsed().as_secs_f64() * 1e3;
        let bytes = glue.compiled.proof_bytes(&params, &pub_in, &proof).unwrap();
        let ta = if let Some(ref c) = compiler {
            let bin = c.compile_farkas_cert(&a, &b, &work_dir).unwrap();
            let out = bin.run(&y).unwrap();
            assert_eq!(out.result_word, 0);
            format!("match ({}B)", bin.binary_bytes)
        } else {
            "n/a".into()
        };
        let st = glue.compiled.stats();
        println!(
            "{:<24} {:>8} {:>8} {:>9.2} {:>9.2} {:>9} {:>12}",
            "farkas_cert (6x4)", st.total_rows, st.claims, prove_ms, verify_ms, bytes, ta
        );
    }

    // 4. `@merkle_verify` (depth 4 & depth 8, `@blake3` and `@sha256`)
    for (label, depth, hash, check_ta) in [
        ("merkle_d4_blake3", 4usize, HashCoproc::Blake3, false),
        ("merkle_d4_sha256", 4usize, HashCoproc::Sha256, true),
        ("merkle_d8_blake3", 8usize, HashCoproc::Blake3, false),
        ("merkle_d8_sha256", 8usize, HashCoproc::Sha256, true),
    ] {
        let leaf = [0x5Au8; 32];
        let sibs: Vec<[u8; 32]> = (0..depth).map(|d| [0x20u8 + d as u8; 32]).collect();
        let idx = 0x5Bu64 & ((1u64 << depth) - 1);
        let root = compute_merkle_root(hash, &leaf, idx, &sibs);
        let glue = MerkleVerifyGlue::build(depth, hash).unwrap();
        let (pub_in, wit) = glue.inputs_and_witness(&leaf, idx, &sibs, &root).unwrap();
        let tp = Instant::now();
        let proof = glue.compiled.prove(&params, &pub_in, &wit, [4; 32]).unwrap();
        let prove_ms = tp.elapsed().as_secs_f64() * 1e3;
        let tv = Instant::now();
        glue.compiled.verify(&params, &pub_in, &proof).unwrap();
        let verify_ms = tv.elapsed().as_secs_f64() * 1e3;
        let bytes = glue.compiled.proof_bytes(&params, &pub_in, &proof).unwrap();
        let ta = if check_ta {
            if let Some(ref c) = compiler {
                let bin = c.compile_merkle_verify(depth, &work_dir).unwrap();
                let mut heap = vec![0u64; 16 + 5 * depth];
                for (k, w) in panzk_zkvm::le_words(&leaf).into_iter().enumerate() {
                    heap[k] = w;
                }
                for (k, w) in panzk_zkvm::le_words(&root).into_iter().enumerate() {
                    heap[12 + k] = w;
                }
                for (d, sib) in sibs.iter().enumerate() {
                    for (k, w) in panzk_zkvm::le_words(sib).into_iter().enumerate() {
                        heap[16 + 4 * d + k] = w;
                    }
                    heap[16 + 4 * depth + d] = (idx >> d) & 1;
                }
                let out = bin.run(&heap).unwrap();
                assert_eq!(out.result_word, 0);
                assert_eq!(out.out_words, panzk_zkvm::le_words(&root));
                format!("match ({}B)", bin.binary_bytes)
            } else {
                "n/a".into()
            }
        } else {
            "blake3-zk".into()
        };
        let st = glue.compiled.stats();
        println!(
            "{:<24} {:>8} {:>8} {:>9.2} {:>9.2} {:>9} {:>12}",
            label, st.total_rows, st.claims, prove_ms, verify_ms, bytes, ta
        );
    }

    let _ = std::fs::remove_dir_all(&work_dir);
}

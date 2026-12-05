//! Positive and descriptive negative rejection tests for the verified angelic zkVM certificates
//! (`lean/PanZk/Compile/AngelicCert.lean` <-> `crates/panzk-zkvm/src/angelic_cert.rs` +
//! `crates/panzk-zkvm/src/target_a.rs`).

use panzk_voleith::Params;
use panzk_zkvm::angelic_cert::{
    FARKAS_BOUND, FarkasCertGlue, MerkleVerifyGlue, U256AddGlue, U256ModWitnessGlue,
    compute_merkle_root, eval_farkas_result, u256_add, u256_mul_u64, u256_sub,
};
use panzk_zkvm::app_glue::HashCoproc;
use panzk_zkvm::target_a::{
    TargetACompiler, farkas_cert_pancake_source, merkle_verify_pancake_source,
    u256_add_pancake_source,
};

#[test]
fn u256_add_proves_carry_propagation_and_rejects_tampered_sum_or_carry() {
    let params = Params::qrom_s();
    let glue = U256AddGlue::build().unwrap();

    // Full 4-limb carry propagation across all 64-bit boundaries (`2^256 - 1 + 42`).
    let a = [u64::MAX, u64::MAX, u64::MAX, u64::MAX];
    let b = [42, 0, 0, 0];
    let (sum, carry) = u256_add(a, b);
    assert_eq!(sum, [41, 0, 0, 0]);
    assert!(carry);

    let (pub_in, wit) = glue.inputs_and_witness(a, b, sum, carry);
    assert!(glue.compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = glue.compiled.prove(&params, &pub_in, &wit, [0x11; 32]).unwrap();
    assert_eq!(glue.compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Negative test 1: tampered output limb rejected at both prove and verify.
    let mut bad_sum = sum;
    bad_sum[2] ^= 1;
    let (bad_pub, _) = glue.inputs_and_witness(a, b, bad_sum, carry);
    assert!(!glue.compiled.check_witness(&bad_pub, &wit).unwrap());
    assert!(glue.compiled.verify(&params, &bad_pub, &proof).is_err());

    // Negative test 2: flipped carry-out bit rejected.
    let (bad_carry_pub, _) = glue.inputs_and_witness(a, b, sum, !carry);
    assert!(!glue.compiled.check_witness(&bad_carry_pub, &wit).unwrap());
    assert!(glue.compiled.prove(&params, &bad_carry_pub, &wit, [0x12; 32]).is_err());
}

#[test]
fn u256_mod_witness_proves_exact_reduction_and_rejects_remainder_ge_modulus() {
    let params = Params::qrom_s();
    let glue = U256ModWitnessGlue::build().unwrap();

    // Real 256-bit modulus (secp256k1-like 256-bit prime shape: `2^255 - 19`, high limb < 2^63).
    let modulus = [0xFFFF_FFFF_FFFF_FFED, u64::MAX, u64::MAX, 0x7FFF_FFFF_FFFF_FFFF];
    let q = 3u64;
    let r = [0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0, 7, 1];
    assert!(u256_sub(r, modulus).1, "remainder must be < modulus");
    // Construct `x = q * modulus + r` (note `3 * (2^255 - 19) > 2^256`, so use `M < 2^254`).
    let m = [0xFFFF_FFFF_FFFF_FFED, u64::MAX, u64::MAX, 0x1FFF_FFFF_FFFF_FFFF];
    let prod = u256_mul_u64(m, q).expect("fits in u256");
    let (x, c) = u256_add(prod, r);
    assert!(!c, "x fits in u256");
    assert!(u256_sub(r, m).1);

    let (pub_in, wit) = glue.inputs_and_witness(x, m, q, r);
    assert!(glue.compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = glue.compiled.prove(&params, &pub_in, &wit, [0x21; 32]).unwrap();
    assert_eq!(glue.compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Negative test 1 (`u256_mod_forged_remainder_ge_modulus_rejected`):
    // Prover tries `(q - 1, r + m)` which STILL satisfies `(q-1)*m + (r+m) == x` but violates `r < m`!
    let (forged_r, fc) = u256_add(r, m);
    assert!(!fc);
    assert!(!u256_sub(forged_r, m).1, "forged remainder is >= modulus");
    let (forged_pub, forged_wit) = glue.inputs_and_witness(x, m, q - 1, forged_r);
    assert!(!glue.compiled.check_witness(&forged_pub, &forged_wit).unwrap());
    assert!(glue.compiled.prove(&params, &forged_pub, &forged_wit, [0x22; 32]).is_err());

    // Negative test 2: wrong public remainder rejected by verifier.
    let mut wrong_r = r;
    wrong_r[0] ^= 1;
    let (wrong_pub, _) = glue.inputs_and_witness(x, m, q, wrong_r);
    assert!(glue.compiled.verify(&params, &wrong_pub, &proof).is_err());
}

#[test]
fn farkas_cert_proves_infeasibility_and_rejects_wraparound_forgery() {
    let params = Params::qrom_s();

    // Infeasible integer linear system:
    //   x + y <= 1
    //  -x     <= -2   (i.e. x >= 2)
    //     -y  <= -2   (i.e. y >= 2)
    // Farkas certificate: y = [1, 1, 1] -> y^T A = [0, 0], y^T b = 1 - 2 - 2 = -3 < 0.
    let a = vec![vec![1, 1], vec![-1, 0], vec![0, -1]];
    let b = vec![1, -2, -2];
    let y = vec![1u64, 1, 1];
    assert_eq!(eval_farkas_result(&a, &b, &y), 0);

    let glue = FarkasCertGlue::build(a.clone(), b.clone()).unwrap();
    let (pub_in, wit) = glue.inputs_and_witness(&y).unwrap();
    assert!(glue.compiled.check_witness(&pub_in, &wit).unwrap());
    let proof = glue.compiled.prove(&params, &pub_in, &wit, [0x31; 32]).unwrap();
    assert_eq!(glue.compiled.verify(&params, &pub_in, &proof), Ok(()));

    // Negative test 1: non-zero dual column (`y = [1, 2, 1]` -> y^T A = [-1, 0] != 0) rejected.
    let bad_col_y = vec![1u64, 2, 1];
    assert_ne!(eval_farkas_result(&a, &b, &bad_col_y), 0);
    let (p1, w1) = glue.inputs_and_witness(&bad_col_y).unwrap();
    assert!(!glue.compiled.check_witness(&p1, &w1).unwrap());
    assert!(glue.compiled.prove(&params, &p1, &w1, [0x32; 32]).is_err());

    // Negative test 2: zero certificate (`y = [0, 0, 0]` -> y^T b = 0, NOT < 0) rejected.
    let zero_y = vec![0u64, 0, 0];
    assert_ne!(eval_farkas_result(&a, &b, &zero_y), 0);
    let (p2, w2) = glue.inputs_and_witness(&zero_y).unwrap();
    assert!(!glue.compiled.check_witness(&p2, &w2).unwrap());

    // Negative test 3 (`farkas_unbounded_witness_wraparound_forges_feasible_system`):
    // Feasible 1x1 system `2 * x <= 1` (`x = 0` is a solution).
    // Malicious prover supplies `y = [2^63]` which satisfies `y * 2 == 0 (mod 2^64)` AND
    // `(y * 1) as i64 == i64::MIN < 0`, but MUST be rejected by our `y_i < 2^16` range guard!
    let feas_a = vec![vec![2]];
    let feas_b = vec![1];
    let y_forged = vec![1u64 << 63];
    assert_eq!(y_forged[0].wrapping_mul(2), 0, "modular wraparound fools unguarded col check");
    assert!((y_forged[0].wrapping_mul(1) as i64) < 0, "wraparound fools unguarded signed rhs check");
    assert!(y_forged[0] >= FARKAS_BOUND);
    assert_ne!(eval_farkas_result(&feas_a, &feas_b, &y_forged), 0);

    let feas_glue = FarkasCertGlue::build(feas_a, feas_b).unwrap();
    let (fp, fw) = feas_glue.inputs_and_witness(&y_forged).unwrap();
    assert!(!feas_glue.compiled.check_witness(&fp, &fw).unwrap());
    assert!(feas_glue.compiled.prove(&params, &fp, &fw, [0x33; 32]).is_err());
}

#[test]
fn merkle_verify_proves_both_hashes_and_rejects_tampered_sibling_direction_and_root() {
    let params = Params::qrom_s();
    let depth = 4usize;
    let leaf = [0xA5u8; 32];
    let siblings: Vec<[u8; 32]> = (0..depth).map(|d| [0x10u8 + d as u8; 32]).collect();
    let idx = 11u64; // binary 1011 -> [1, 1, 0, 1]

    for hash in [HashCoproc::Blake3, HashCoproc::Sha256] {
        let root = compute_merkle_root(hash, &leaf, idx, &siblings);
        let glue = MerkleVerifyGlue::build(depth, hash).unwrap();
        let (pub_in, wit) = glue.inputs_and_witness(&leaf, idx, &siblings, &root).unwrap();

        assert!(glue.compiled.check_witness(&pub_in, &wit).unwrap());
        let proof = glue.compiled.prove(&params, &pub_in, &wit, [0x41; 32]).unwrap();
        assert_eq!(glue.compiled.verify(&params, &pub_in, &proof), Ok(()));

        // Negative test 1: tampered public root rejected by verifier.
        let mut wrong_root = root;
        wrong_root[0] ^= 1;
        let (bad_pub, _) = glue.inputs_and_witness(&leaf, idx, &siblings, &wrong_root).unwrap();
        assert!(glue.compiled.verify(&params, &bad_pub, &proof).is_err());

        // Negative test 2: flipped angelic direction bit (`idx ^ 1`) rejected.
        let (p_dir, w_dir) = glue.inputs_and_witness(&leaf, idx ^ 1, &siblings, &root).unwrap();
        assert!(!glue.compiled.check_witness(&p_dir, &w_dir).unwrap());
        assert!(glue.compiled.prove(&params, &p_dir, &w_dir, [0x42; 32]).is_err());

        // Negative test 3: tampered sibling byte rejected.
        let mut bad_sibs = siblings.clone();
        bad_sibs[2][15] ^= 0x80;
        let (p_sib, w_sib) = glue.inputs_and_witness(&leaf, idx, &bad_sibs, &root).unwrap();
        assert!(!glue.compiled.check_witness(&p_sib, &w_sib).unwrap());

        // Negative test 4: non-boolean angelic direction word (`dir_0 = 2`, violates `dir >> 1 == 0`) rejected!
        let bad_raw_dirs = vec![2, 1, 0, 1];
        let (p_raw, w_raw) = glue.inputs_and_raw_witness(&leaf, &bad_raw_dirs, &siblings, &root).unwrap();
        assert!(!glue.compiled.check_witness(&p_raw, &w_raw).unwrap());
        assert!(glue.compiled.prove(&params, &p_raw, &w_raw, [0x43; 32]).is_err());
    }
}

#[test]
fn target_a_pancake_sources_have_expected_structure_and_optional_cakeml_dual_target() {
    // Always verify source structure even without `CAKE_BIN`.
    let u256_src = u256_add_pancake_source();
    assert!(u256_src.contains("fun u256_add_check(1 base)"));
    assert!(u256_src.contains("<+"));

    let a = vec![vec![1, 1], vec![-1, 0], vec![0, -1]];
    let b = vec![1, -2, -2];
    let farkas_src = farkas_cert_pancake_source(&a, &b);
    assert!(farkas_src.contains("fun farkas_check(1 base)"));
    assert!(farkas_src.contains("<+ 65536"));

    let merkle_src = merkle_verify_pancake_source(4);
    assert!(merkle_src.contains("@sha256(base + 32, 64, base, 32);"));

    // When `CAKE_BIN` is set, run full live CakeML native Target A vs Target B ZK bit-exact checks!
    let Some(compiler) = TargetACompiler::from_env() else {
        return;
    };
    let work_dir = std::env::temp_dir().join(format!("panzk_angelic_test_{}", std::process::id()));
    let params = Params::qrom_s();

    // 1. Dual-target `u256_add`: CakeML native x86-64 vs Target B ZK.
    let u256_bin = compiler.compile_u256_add(&work_dir).unwrap();
    let u256_glue = U256AddGlue::build().unwrap();
    let va = [u64::MAX, u64::MAX, 0x1122_3344_5566_7788, u64::MAX];
    let vb = [7, 0, 0xFFEEDD00_11223344, 0];
    let (vsum, vcarry) = u256_add(va, vb);
    let mut heap_u256 = Vec::with_capacity(13);
    heap_u256.extend_from_slice(&va);
    heap_u256.extend_from_slice(&vb);
    heap_u256.extend_from_slice(&vsum);
    heap_u256.push(u64::from(vcarry));
    let out_a = u256_bin.run(&heap_u256).unwrap();
    assert_eq!(out_a.result_word, 0);
    assert_eq!(&out_a.out_words[0..4], &vsum);
    assert_eq!(out_a.out_words[4], u64::from(vcarry));
    let (upub, uwit) = u256_glue.inputs_and_witness(va, vb, vsum, vcarry);
    let uproof = u256_glue.compiled.prove(&params, &upub, &uwit, [0x51; 32]).unwrap();
    assert_eq!(u256_glue.compiled.verify(&params, &upub, &uproof), Ok(()));
    // Tampered carry rejected by BOTH Target A and Target B!
    heap_u256[12] ^= 1;
    assert_ne!(u256_bin.run(&heap_u256).unwrap().result_word, 0);

    // 2. Dual-target `@farkas_cert`: CakeML native x86-64 vs Target B ZK.
    let farkas_bin = compiler.compile_farkas_cert(&a, &b, &work_dir).unwrap();
    let farkas_glue = FarkasCertGlue::build(a.clone(), b.clone()).unwrap();
    let y_ok = [1u64, 1, 1];
    assert_eq!(farkas_bin.run(&y_ok).unwrap().result_word, eval_farkas_result(&a, &b, &y_ok));
    assert_eq!(farkas_bin.run(&y_ok).unwrap().result_word, 0);
    let (fpub, fwit) = farkas_glue.inputs_and_witness(&y_ok).unwrap();
    let fproof = farkas_glue.compiled.prove(&params, &fpub, &fwit, [0x52; 32]).unwrap();
    assert_eq!(farkas_glue.compiled.verify(&params, &fpub, &fproof), Ok(()));
    // Tampered witness rejected with identical nonzero result on Target A & rejected on Target B!
    let y_bad = [1u64, 2, 1];
    assert_eq!(farkas_bin.run(&y_bad).unwrap().result_word, eval_farkas_result(&a, &b, &y_bad));
    assert_ne!(farkas_bin.run(&y_bad).unwrap().result_word, 0);

    // 3. Dual-target `@merkle_verify` (depth 4, `@sha256` FFI): CakeML native x86-64 vs Target B ZK!
    let depth = 4usize;
    let merkle_bin = compiler.compile_merkle_verify(depth, &work_dir).unwrap();
    let merkle_glue = MerkleVerifyGlue::build(depth, HashCoproc::Sha256).unwrap();
    let leaf = [0x3Cu8; 32];
    let sibs: Vec<[u8; 32]> = (0..depth).map(|d| [0x70u8 + d as u8; 32]).collect();
    let idx = 9u64;
    let root = compute_merkle_root(HashCoproc::Sha256, &leaf, idx, &sibs);
    let mut heap_m = vec![0u64; 16 + 5 * depth];
    for (k, w) in panzk_zkvm::le_words(&leaf).into_iter().enumerate() {
        heap_m[k] = w;
    }
    for (k, w) in panzk_zkvm::le_words(&root).into_iter().enumerate() {
        heap_m[12 + k] = w;
    }
    for (d, sib) in sibs.iter().enumerate() {
        for (k, w) in panzk_zkvm::le_words(sib).into_iter().enumerate() {
            heap_m[16 + 4 * d + k] = w;
        }
        heap_m[16 + 4 * depth + d] = (idx >> d) & 1;
    }
    let m_out_a = merkle_bin.run(&heap_m).unwrap();
    assert_eq!(m_out_a.result_word, 0);
    assert_eq!(m_out_a.out_words, panzk_zkvm::le_words(&root));
    let (mpub, mwit) = merkle_glue.inputs_and_witness(&leaf, idx, &sibs, &root).unwrap();
    let mproof = merkle_glue.compiled.prove(&params, &mpub, &mwit, [0x53; 32]).unwrap();
    assert_eq!(merkle_glue.compiled.verify(&params, &mpub, &mproof), Ok(()));
    // Flip direction bit -> BOTH Target A and Target B reject!
    heap_m[16 + 4 * depth] ^= 1;
    assert_ne!(merkle_bin.run(&heap_m).unwrap().result_word, 0);

    let _ = std::fs::remove_dir_all(&work_dir);
}

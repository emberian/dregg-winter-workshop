//! End-to-end tests for general Lean-emitted `ProgramBundle` / `WiringSpec` programs on both
//! plain and zero-knowledge hiding spines (`CompiledZkvmProgram`), plus live CakeML `Target A`
//! (`cake --pancake --target=x64`) ↔ `Target B` (hiding ZK spine) bit-exact dual-target checks.

use dsig_binfield::BinExt;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_twist::ColumnId;
use panzk_xorand::blake3::blake3_hash;
use panzk_zkvm::bundle::{
    BundleError, CompiledZkvmProgram, ProgramStatement, ProgramWitness, RamCycleKind,
};
use panzk_zkvm::program::MAGIC;
use panzk_zkvm::target_a::{TargetACompiler, verify_bundle_dual_target};
use panzk_zkvm::le_words;

const BASE: u64 = 4096;

fn words_to_le_bytes(ws: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(ws.len() * 8);
    for &w in ws {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

fn kv_commit_instance(
    table: [u64; 8],
    idx: u64,
    delta: u64,
    threshold: u64,
) -> (ProgramStatement, ProgramWitness, [u64; 8]) {
    let old_root = le_words(&blake3_hash(&words_to_le_bytes(&table)));
    let mut updated = table;
    let slot = (idx & 7) as usize;
    let old_val = table[slot];
    updated[slot] = if old_val < threshold {
        old_val.wrapping_add(delta)
    } else {
        old_val.wrapping_add(delta.wrapping_shl(1))
    };
    let new_root = le_words(&blake3_hash(&words_to_le_bytes(&updated)));
    let mut pub_inputs = Vec::with_capacity(10);
    pub_inputs.extend_from_slice(&old_root);
    pub_inputs.extend_from_slice(&new_root);
    pub_inputs.push(delta);
    pub_inputs.push(threshold);
    let stmt = ProgramStatement { base: BASE, pub_inputs, pub_outputs: vec![] };
    let wit = ProgramWitness { init_mem: table.to_vec(), sec_inputs: vec![idx] };
    (stmt, wit, updated)
}

fn merkle_pair_hash(leaf: &[u64; 4], sib: &[u64; 4], dir: u64) -> Vec<u64> {
    let mut buf = Vec::with_capacity(64);
    if (dir & 1) == 0 {
        buf.extend_from_slice(&words_to_le_bytes(leaf));
        buf.extend_from_slice(&words_to_le_bytes(sib));
    } else {
        buf.extend_from_slice(&words_to_le_bytes(sib));
        buf.extend_from_slice(&words_to_le_bytes(leaf));
    }
    le_words(&sha256(&buf))
}

fn merkle_update_instance(
    leaf: [u64; 4],
    sib: [u64; 4],
    dir: u64,
    delta: u64,
    tag: u64,
) -> (ProgramStatement, ProgramWitness, [u64; 4]) {
    let old_root = merkle_pair_hash(&leaf, &sib, dir);
    let mut new_leaf = leaf;
    new_leaf[0] = leaf[0].wrapping_add(delta);
    new_leaf[1] = leaf[1] ^ tag;
    let new_root = merkle_pair_hash(&new_leaf, &sib, dir);
    let mut pub_inputs = Vec::with_capacity(10);
    pub_inputs.extend_from_slice(&old_root);
    pub_inputs.extend_from_slice(&new_root);
    pub_inputs.push(delta);
    pub_inputs.push(tag);
    let mut init_mem = Vec::with_capacity(8);
    init_mem.extend_from_slice(&leaf);
    init_mem.extend_from_slice(&sib);
    let stmt = ProgramStatement { base: BASE, pub_inputs, pub_outputs: vec![] };
    let wit = ProgramWitness { init_mem, sec_inputs: vec![dir] };
    (stmt, wit, new_leaf)
}

#[test]
fn slice_k4_bundle_proves_plain_and_zk_without_hardcoded_program_rs() {
    let plain = CompiledZkvmProgram::embedded_slice_k4(false).expect("slice_k4 plain bundle");
    let zk = CompiledZkvmProgram::embedded_slice_k4(true).expect("slice_k4 zk bundle");
    assert_eq!(plain.spec().name, "slice_k4");
    assert_eq!(plain.spec().hash_calls.len(), 1);

    let payload: Vec<u8> = (0..32).map(|i| (11 * i + 5) as u8).collect();
    let digest = le_words(&sha256(&payload));
    let mut init_mem = vec![MAGIC, 32];
    init_mem.extend(le_words(&payload));
    let stmt = ProgramStatement { base: BASE, pub_inputs: digest, pub_outputs: vec![] };
    let wit = ProgramWitness { init_mem, sec_inputs: vec![] };

    let exec = plain.evaluate(&stmt, &wit).unwrap();
    assert_eq!(exec.result_word, 0);
    assert_eq!(exec.ok_word, 1);

    let p_proof = plain.prove(&stmt, &wit, [0x11; 32]).unwrap();
    plain.verify(&stmt, &p_proof).unwrap();

    let z_proof = zk.zk_prove(&stmt, &wit, [0x12; 32]).unwrap();
    zk.zk_verify(&stmt, &z_proof).unwrap();

    // Tampered public digest rejected by ZK verifier.
    let mut bad_stmt = stmt.clone();
    bad_stmt.pub_inputs[0] ^= 1;
    assert!(zk.zk_verify(&bad_stmt, &z_proof).is_err());

    // Tampered magic rejected by prover with WitnessMismatch.
    let mut bad_wit = wit.clone();
    bad_wit.init_mem[0] ^= 1 << 40;
    assert!(matches!(zk.zk_prove(&stmt, &bad_wit, [0x13; 32]), Err(BundleError::WitnessMismatch(_))));
}

#[test]
fn kv_commit_blake3_proves_dynamic_ram_ite_and_dual_blake3_plain_and_zk() {
    let plain = CompiledZkvmProgram::embedded_kv_commit_blake3(false).expect("kv_commit_blake3 plain");
    let zk = CompiledZkvmProgram::embedded_kv_commit_blake3(true).expect("kv_commit_blake3 zk");
    assert_eq!(plain.spec().name, "kv_commit_blake3");
    assert_eq!(plain.spec().hash_calls.len(), 2);

    let table: [u64; 8] = [
        100,
        250,
        500,
        1_000,
        0x1122_3344_5566_7788,
        42,
        999_999,
        7,
    ];

    // Branch 1 (`old_val < threshold`): `table[3] = 1000 < 5000` -> `1000 + 77 = 1077`.
    let (stmt1, wit1, exp1) = kv_commit_instance(table, 3, 77, 5_000);
    let exec1 = plain.evaluate(&stmt1, &wit1).unwrap();
    assert_eq!(exec1.result_word, 0);
    assert_eq!(exec1.ok_word, 1);
    assert_eq!(&exec1.final_mem[..8], &exp1);
    assert_eq!(exec1.final_mem[3], 1_077);

    let p1 = plain.prove(&stmt1, &wit1, [0x21; 32]).unwrap();
    plain.verify(&stmt1, &p1).unwrap();

    // Branch 2 (`old_val >= threshold`): `table[6] = 999_999 >= 5000` -> `999_999 + 2*77 = 1_000_153`.
    let (stmt2, wit2, exp2) = kv_commit_instance(table, 6, 77, 5_000);
    let exec2 = zk.evaluate(&stmt2, &wit2).unwrap();
    assert_eq!(exec2.result_word, 0);
    assert_eq!(&exec2.final_mem[..8], &exp2);
    assert_eq!(exec2.final_mem[6], 1_000_153);

    let z2 = zk.zk_prove(&stmt2, &wit2, [0x22; 32]).unwrap();
    zk.zk_verify(&stmt2, &z2).unwrap();
    let (z_bytes, z_parts) = z2.byte_len();
    eprintln!(
        "[kv_commit_blake3 ZK] gates={} hash_blocks={} table=2^{} proof={} B parts={:?}",
        zk.gates(),
        zk.hash_block_count(),
        zk.layout().bit_vars() + 1,
        z_bytes,
        z_parts
    );

    // Negative 1: tampered public `new_root` rejected by ZK verifier.
    let mut bad_stmt = stmt2.clone();
    bad_stmt.pub_inputs[5] ^= 1;
    assert!(zk.zk_verify(&bad_stmt, &z2).is_err());

    // Negative 2: out-of-range secret index `idx = 8` rejected (`result_word == 1`).
    let mut bad_idx = wit2.clone();
    bad_idx.sec_inputs[0] = 8;
    let bad_exec = zk.evaluate(&stmt2, &bad_idx).unwrap();
    assert_ne!(bad_exec.result_word, 0);
    assert!(matches!(zk.zk_prove(&stmt2, &bad_idx, [0x23; 32]), Err(BundleError::WitnessMismatch(_))));

    // Negative 3: tampered dynamic store value in committed Twist table rejected by ZK verifier!
    let store_cycle = zk
        .spec()
        .ram_cycles
        .iter()
        .position(|c| matches!(c, RamCycleKind::Store { .. }))
        .expect("dynamic store cycle");
    let mut rng = XofRng::from_seed([0x24; 32]);
    let mut bad_table = zk.zk_table(&exec2, &mut rng).unwrap();
    let p_wv = zk.ram_bit(ColumnId::Wv, store_cycle, 0);
    bad_table[p_wv / 64] ^= 1u64 << (p_wv % 64);
    let forged = zk.zk_prove_table(&stmt2, &bad_table, &mut rng).unwrap();
    assert!(zk.zk_verify(&stmt2, &forged).is_err());

    // Negative 4: tampered BLAKE3 revealed final value rejected by `hc0_b0`!
    let mut forged_b3 = z2.clone();
    forged_b3.hash_blocks[0].finals[0] += BinExt::ONE;
    assert!(zk.zk_verify(&stmt2, &forged_b3).is_err());
}

#[test]
fn merkle_update_sha256_proves_branchless_swap_stores_and_dual_sha256_plain_and_zk() {
    let plain = CompiledZkvmProgram::embedded_merkle_update_sha256(false).expect("merkle_update plain");
    let zk = CompiledZkvmProgram::embedded_merkle_update_sha256(true).expect("merkle_update zk");
    assert_eq!(plain.spec().name, "merkle_update_sha256");
    assert_eq!(plain.spec().hash_calls.len(), 2);
    assert_eq!(plain.hash_block_count(), 4); // 2 calls x 2 chained SHA-256 blocks each!

    let leaf: [u64; 4] = [1_000_000, 0xCAFE_BABE_DEAD_BEEF, 0x0123_4567_89AB_CDEF, 99];
    let sib: [u64; 4] = [0xAAAA_BBBB_CCCC_DDDD, 0x1111_2222_3333_4444, 77, 88];

    // Direction 0 (`leaf || sib`) on plain spine.
    let (stmt0, wit0, exp_leaf0) = merkle_update_instance(leaf, sib, 0, 500, 0xFF00_00FF);
    let exec0 = plain.evaluate(&stmt0, &wit0).unwrap();
    assert_eq!(exec0.result_word, 0);
    assert_eq!(&exec0.final_mem[..4], &exp_leaf0);
    let p0 = plain.prove(&stmt0, &wit0, [0x31; 32]).unwrap();
    plain.verify(&stmt0, &p0).unwrap();

    // Direction 1 (`sib || leaf`) on hiding ZK spine!
    let (stmt1, wit1, exp_leaf1) = merkle_update_instance(leaf, sib, 1, 500, 0xFF00_00FF);
    let exec1 = zk.evaluate(&stmt1, &wit1).unwrap();
    assert_eq!(exec1.result_word, 0);
    assert_eq!(&exec1.final_mem[..4], &exp_leaf1);

    let z1 = zk.zk_prove(&stmt1, &wit1, [0x32; 32]).unwrap();
    zk.zk_verify(&stmt1, &z1).unwrap();
    let (z_bytes, z_parts) = z1.byte_len();
    eprintln!(
        "[merkle_update_sha256 ZK] gates={} hash_blocks={} table=2^{} proof={} B parts={:?}",
        zk.gates(),
        zk.hash_block_count(),
        zk.layout().bit_vars() + 1,
        z_bytes,
        z_parts
    );

    // Negative 1: non-boolean direction word `dir = 2` rejected (`dir >>> 1 != 0`).
    let mut bad_dir = wit1.clone();
    bad_dir.sec_inputs[0] = 2;
    assert_ne!(zk.evaluate(&stmt1, &bad_dir).unwrap().result_word, 0);
    assert!(matches!(zk.zk_prove(&stmt1, &bad_dir, [0x33; 32]), Err(BundleError::WitnessMismatch(_))));

    // Negative 2: u64 overflow in `leaf[0] + delta` rejected (`ovf == 1`).
    let (stmt_ovf, wit_ovf, _) = merkle_update_instance(
        [u64::MAX - 5, leaf[1], leaf[2], leaf[3]],
        sib,
        1,
        10,
        0x55,
    );
    assert_ne!(zk.evaluate(&stmt_ovf, &wit_ovf).unwrap().result_word, 0);
    assert!(matches!(zk.zk_prove(&stmt_ovf, &wit_ovf, [0x34; 32]), Err(BundleError::WitnessMismatch(_))));

    // Negative 3: tampered public `new_root` rejected by ZK verifier.
    let mut bad_stmt = stmt1.clone();
    bad_stmt.pub_inputs[7] ^= 0x80;
    assert!(zk.zk_verify(&bad_stmt, &z1).is_err());

    // Negative 4: tampered chained second SHA-256 block rejected!
    let mut forged_sha = z1.clone();
    forged_sha.hash_blocks[1].finals[2] += BinExt::ONE;
    assert!(zk.zk_verify(&stmt1, &forged_sha).is_err());

    // Negative 5: tampered internal program wire rejected!
    let mut rng = XofRng::from_seed([0x35; 32]);
    let mut bad_table = zk.zk_table(&exec1, &mut rng).unwrap();
    let p_wire = zk.prog_wire_position(zk.gates() / 2);
    bad_table[p_wire / 64] ^= 1u64 << (p_wire % 64);
    let forged_prog = zk.zk_prove_table(&stmt1, &bad_table, &mut rng).unwrap();
    assert!(zk.zk_verify(&stmt1, &forged_prog).is_err());
}

#[test]
fn dual_target_cakeml_target_a_vs_target_b_zk_bundles() {
    let kv_pnk = include_str!("../artifacts/bundles/kv_commit_blake3.pnk");
    let merkle_pnk = include_str!("../artifacts/bundles/merkle_update_sha256.pnk");
    let slice_pnk = include_str!("../artifacts/bundles/slice_k4.pnk");
    assert!(kv_pnk.contains("@blake3("));
    assert!(merkle_pnk.contains("@sha256("));
    assert!(slice_pnk.contains("@sha256("));

    let Some(compiler) = TargetACompiler::from_env() else {
        return;
    };
    let work_dir = std::env::temp_dir().join(format!("panzk_bundle_dual_{}", std::process::id()));

    // 1. `kv_commit_blake3`: CakeML Target A (native x86-64 + ffiblake3) <-> Target B hiding ZK spine!
    let kv_zk = CompiledZkvmProgram::embedded_kv_commit_blake3(true).unwrap();
    let kv_bin = compiler.compile_bundle(&kv_zk, kv_pnk, &work_dir).unwrap();
    let table: [u64; 8] = [10, 20, 30, 40, 50, 60, 70, 80];
    let (kv_stmt_lo, kv_wit_lo, _) = kv_commit_instance(table, 2, 15, 100);
    let rep_lo = verify_bundle_dual_target(&kv_zk, &kv_bin, &kv_stmt_lo, &kv_wit_lo, [0x41; 32]).unwrap();
    assert_eq!(rep_lo.target_a_result, 0);
    assert_eq!(rep_lo.final_mem_words[2], 45);
    eprintln!(
        "[DUAL kv_commit_blake3 lo] A={} asm/{} B ELF ({:.1} ms cake, {:.2} ms exec) | B ZK prove={:.1} ms verify={:.1} ms proof={} B",
        kv_bin.asm_lines,
        kv_bin.binary_bytes,
        kv_bin.cake_time.as_secs_f64() * 1e3,
        rep_lo.target_a_exec.as_secs_f64() * 1e3,
        rep_lo.target_b_prove.unwrap().as_secs_f64() * 1e3,
        rep_lo.target_b_verify.unwrap().as_secs_f64() * 1e3,
        rep_lo.proof_bytes.unwrap(),
    );

    // `old_val >= threshold` branch
    let (kv_stmt_hi, kv_wit_hi, _) = kv_commit_instance(table, 7, 15, 50);
    let rep_hi = verify_bundle_dual_target(&kv_zk, &kv_bin, &kv_stmt_hi, &kv_wit_hi, [0x42; 32]).unwrap();
    assert_eq!(rep_hi.target_a_result, 0);
    assert_eq!(rep_hi.final_mem_words[7], 110);

    // Tampered out-of-range idx = 9: bit-exact nonzero mismatch mask on A & B, B refuses!
    let mut kv_bad_wit = kv_wit_lo.clone();
    kv_bad_wit.sec_inputs[0] = 9;
    let rep_bad = verify_bundle_dual_target(&kv_zk, &kv_bin, &kv_stmt_lo, &kv_bad_wit, [0x43; 32]).unwrap();
    assert_ne!(rep_bad.target_a_result, 0);
    assert_eq!(rep_bad.target_a_result, rep_bad.target_b_result);
    assert!(rep_bad.proof_bytes.is_none());

    // 2. `merkle_update_sha256`: CakeML Target A (native x86-64 + ffisha256) <-> Target B hiding ZK spine!
    let mk_zk = CompiledZkvmProgram::embedded_merkle_update_sha256(true).unwrap();
    let mk_bin = compiler.compile_bundle(&mk_zk, merkle_pnk, &work_dir).unwrap();
    let leaf: [u64; 4] = [500, 0x1234_5678, 0x9ABC_DEF0, 7];
    let sib: [u64; 4] = [0xDEAD_BEEF, 0xCAFE_BABE, 11, 22];

    for dir in [0u64, 1u64] {
        let (mk_stmt, mk_wit, exp_leaf) = merkle_update_instance(leaf, sib, dir, 123, 0x5A5A);
        let rep = verify_bundle_dual_target(&mk_zk, &mk_bin, &mk_stmt, &mk_wit, [0x50 + dir as u8; 32]).unwrap();
        assert_eq!(rep.target_a_result, 0);
        assert_eq!(&rep.final_mem_words[..4], &exp_leaf);
        eprintln!(
            "[DUAL merkle_update_sha256 dir={dir}] A={} asm/{} B ELF ({:.1} ms cake, {:.2} ms exec) | B ZK prove={:.1} ms verify={:.1} ms proof={} B",
            mk_bin.asm_lines,
            mk_bin.binary_bytes,
            mk_bin.cake_time.as_secs_f64() * 1e3,
            rep.target_a_exec.as_secs_f64() * 1e3,
            rep.target_b_prove.unwrap().as_secs_f64() * 1e3,
            rep.target_b_verify.unwrap().as_secs_f64() * 1e3,
            rep.proof_bytes.unwrap(),
        );
    }

    // Tampered direction `dir = 3`: bit-exact nonzero mismatch mask on A & B, B refuses!
    let (mk_stmt0, mut mk_bad_wit, _) = merkle_update_instance(leaf, sib, 0, 123, 0x5A5A);
    mk_bad_wit.sec_inputs[0] = 3;
    let rep_mk_bad = verify_bundle_dual_target(&mk_zk, &mk_bin, &mk_stmt0, &mk_bad_wit, [0x55; 32]).unwrap();
    assert_ne!(rep_mk_bad.target_a_result, 0);
    assert_eq!(rep_mk_bad.target_a_result, rep_mk_bad.target_b_result);
    assert!(rep_mk_bad.proof_bytes.is_none());

    // 3. `slice_k4` through the EXACT SAME general Lean-emitted bundle pipeline!
    let sl_zk = CompiledZkvmProgram::embedded_slice_k4(true).unwrap();
    let sl_bin = compiler.compile_bundle(&sl_zk, slice_pnk, &work_dir).unwrap();
    let payload: Vec<u8> = (0..32).map(|i| (3 * i + 1) as u8).collect();
    let mut sl_mem = vec![MAGIC, 32];
    sl_mem.extend(le_words(&payload));
    let sl_stmt = ProgramStatement { base: BASE, pub_inputs: le_words(&sha256(&payload)), pub_outputs: vec![] };
    let sl_wit = ProgramWitness { init_mem: sl_mem, sec_inputs: vec![] };
    let rep_sl = verify_bundle_dual_target(&sl_zk, &sl_bin, &sl_stmt, &sl_wit, [0x61; 32]).unwrap();
    assert_eq!(rep_sl.target_a_result, 0);

    let _ = std::fs::remove_dir_all(&work_dir);
}

/// The hiding bundle prover's blinds under one seed: two witnesses (another secret index, so
/// another statement too) draw unrelated blinds in the program segment's blinding half, one
/// witness draws the same; and one seed with one witness gives one proof.
#[test]
fn kv_commit_zk_blinds_are_bound_to_the_witness() {
    let zk = CompiledZkvmProgram::embedded_kv_commit_blake3(true).expect("kv_commit_blake3 zk");
    let table: [u64; 8] = [100, 250, 500, 1_000, 0x1122_3344_5566_7788, 42, 999_999, 7];
    let (stmt_a, wit_a, _) = kv_commit_instance(table, 3, 77, 5_000);
    let (stmt_b, wit_b, _) = kv_commit_instance(table, 6, 77, 5_000);
    let seg = zk.layout().word_range(zk.layout().id("prog").expect("prog segment"));
    let seed = [0x25; 32];
    let blinds = |stmt: &ProgramStatement, wit: &ProgramWitness| {
        let exec = zk.evaluate(stmt, wit).unwrap();
        let words = zk.zk_table(&exec, &mut zk.zk_prover_rng(stmt, wit, seed)).unwrap();
        words[seg.start + seg.len() / 2..seg.end].to_vec()
    };
    let a = blinds(&stmt_a, &wit_a);
    assert_eq!(a, blinds(&stmt_a, &wit_a));
    assert!(a.iter().zip(blinds(&stmt_b, &wit_b)).all(|(x, y)| *x != y), "blinds shared across witnesses");
    assert_eq!(zk.zk_prove(&stmt_a, &wit_a, seed).unwrap(), zk.zk_prove(&stmt_a, &wit_a, seed).unwrap());
}

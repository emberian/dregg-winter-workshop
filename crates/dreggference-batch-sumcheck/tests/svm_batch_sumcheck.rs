// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real Agave SBF (`LiteSVM`) end-to-end tests, CU benchmarks, and adversarial negative tests
//! executing `target/deploy/dreggference_batch_sumcheck.so` (`pinocchio::no_allocator!()`, `0 B` heap!).

use std::path::PathBuf;
use std::time::Instant;

use dreggference_batch_sumcheck::client::{
    buffer_account_size, build_upload_ixs, ix_chain_sumcheck_to_olab, ix_close_account,
    ix_create_account_with_seed, ix_init_olab_standalone, ix_set_compute_unit_limit, ix_step_olab,
    ix_verify_io_matrices, ix_verify_sumcheck_staged,
};
use dreggference_batch_sumcheck::fp::Fp;
use dreggference_batch_sumcheck::prover::{
    prove_batch_sumcheck_dense, prove_batch_sumcheck_large_tiled, DenseBatchMatmul,
    StaticWeightCommitment,
};
use dreggference_batch_sumcheck::sumcheck::{
    BPSC_STATE_LEN, SC_OFF_IO_VERIFIED, SC_OFF_VERIFIED,
};
use dreggference_batch_sumcheck::zero_copy_olab::{
    required_state_size_for_proof, OFF_PHASE, OFF_STEP_COUNT, OFF_VERIFIED, PHASE_FINAL_COLS,
    PHASE_FINAL_INIT, PHASE_FINAL_UNPACK, PHASE_INIT_AND_JL, PHASE_INIT_LANE,
    PHASE_INIT_LANE_FROM_EQ, PHASE_JL_BETA, PHASE_JL_COMBINE, PHASE_ROUND_FOLD_COLS,
    PHASE_ROUND_FOLD_INIT, PHASE_VERIFIED,
};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const FIXTURE_OLAB_R1: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r1.bin");
const FIXTURE_OLAB_R2: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r2.bin");

fn sbf_so_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push("target/deploy/dreggference_batch_sumcheck.so");
    p
}

struct SvmHarness {
    svm: LiteSVM,
    program_id: Address,
    payer: Keypair,
}

impl SvmHarness {
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        let program_id = Address::new_unique();
        let so_path = sbf_so_path();
        assert!(
            so_path.exists(),
            "Missing compiled SBF program at {} — run `cargo-build-sbf` first",
            so_path.display()
        );
        svm.add_program_from_file(program_id, so_path)
            .expect("load dreggference_batch_sumcheck.so");
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 100_000_000_000)
            .expect("airdrop");
        Self {
            svm,
            program_id,
            payer,
        }
    }

    fn send_tx(&mut self, ixs: &[Instruction]) -> u64 {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let msg = Message::new_with_blockhash(ixs, Some(&self.payer.pubkey()), &bh);
        let tx = Transaction::new(&[&self.payer], msg, bh);
        let meta = self.svm.send_transaction(tx).unwrap_or_else(|e| {
            panic!(
                "SBF tx failed: {:?}\nlogs:\n{}",
                e.err,
                e.meta.logs.join("\n")
            );
        });
        meta.compute_units_consumed
    }

    fn send_tx_err(&mut self, ixs: &[Instruction]) -> litesvm::types::FailedTransactionMetadata {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let msg = Message::new_with_blockhash(ixs, Some(&self.payer.pubkey()), &bh);
        let tx = Transaction::new(&[&self.payer], msg, bh);
        self.svm
            .send_transaction(tx)
            .expect_err("expected SBF tx to be rejected")
    }

    fn alloc_derived_account(&mut self, seed: &str, space: usize) -> (Address, u64, u64) {
        let lamports = self.svm.minimum_balance_for_rent_exemption(space);
        let pk = self.payer.pubkey();
        let (addr, ix) = ix_create_account_with_seed(
            &pk,
            &pk,
            seed,
            lamports,
            space as u64,
            &self.program_id,
        );
        let cu = self.send_tx(&[ix]);
        (addr, lamports, cu)
    }

    fn upload_buffer(&mut self, seed: &str, payload: &[u8]) -> (Address, u64, usize, u64) {
        let space = buffer_account_size(payload.len());
        let (addr, rent, alloc_cu) = self.alloc_derived_account(seed, space);
        let pk = self.payer.pubkey();
        let ixs = build_upload_ixs(&self.program_id, &addr, &pk, payload);
        let mut total_cu = alloc_cu;
        for ix in &ixs {
            total_cu += self.send_tx(std::slice::from_ref(ix));
        }
        (addr, rent, 1 + ixs.len(), total_cu)
    }

    fn close_and_verify_rent_reclaimed(&mut self, target: &Address, expected_rent: u64) -> u64 {
        let recipient = Keypair::new().pubkey();
        self.svm.airdrop(&recipient, 1_000_000).unwrap();
        let before = self.svm.get_balance(&recipient).unwrap();
        let pk = self.payer.pubkey();
        let ix = ix_close_account(&self.program_id, target, &pk, &recipient);
        let cu = self.send_tx(&[ix]);
        let after = self.svm.get_balance(&recipient).unwrap();
        assert_eq!(
            after - before,
            expected_rent,
            "100% rent must be reclaimed on close"
        );
        assert!(
            self.svm.get_account(target).is_none()
                || self.svm.get_account(target).unwrap().lamports == 0
        );
        cu
    }
}

fn phase_name(phase: u8) -> &'static str {
    match phase {
        PHASE_INIT_LANE => "InitLane",
        PHASE_INIT_LANE_FROM_EQ => "InitLaneFromEq",
        PHASE_INIT_AND_JL => "InitAndJl",
        PHASE_JL_BETA => "JlBeta",
        PHASE_JL_COMBINE => "JlCombine",
        PHASE_ROUND_FOLD_INIT => "RoundFoldInit",
        PHASE_ROUND_FOLD_COLS => "RoundFoldCols",
        PHASE_FINAL_INIT => "FinalInit",
        PHASE_FINAL_UNPACK => "FinalUnpack",
        PHASE_FINAL_COLS => "FinalCols",
        PHASE_VERIFIED => "Verified",
        _ => "Unknown",
    }
}

/// Phase-tuned work budget targeting strictly `< 1.0M CU/tx` on every single SBF transaction!
fn budget_for_phase(phase: u8) -> u8 {
    match phase {
        PHASE_INIT_LANE => 2,          // 32 rings/tx (~820k CU)
        PHASE_INIT_LANE_FROM_EQ => 1,  // 4 rings/tx (~550k CU)
        PHASE_INIT_AND_JL => 1,
        PHASE_JL_BETA => 1,            // 1 copy/tx (~425k CU)
        PHASE_JL_COMBINE => 3,         // 48 quads/tx (~725k CU, cuts r2 steps by 426 txs!)
        PHASE_ROUND_FOLD_INIT => 1,    // fine-grained sub-stages (< 700k CU/tx)
        PHASE_ROUND_FOLD_COLS => 1,    // 1 col/tx (~725k CU at rank_a=7)
        PHASE_FINAL_INIT => 1,         // 2 sub-stages (< 720k CU/tx)
        PHASE_FINAL_UNPACK => 2,       // 1,000 coeffs/tx (~872k CU)
        PHASE_FINAL_COLS => 1,         // 1 col/tx (~913k CU at rank_a=9)
        _ => 1,
    }
}

struct OlabRunStats {
    steps: usize,
    peak_cu: u64,
    total_cu: u64,
    phase_counts: [usize; 11],
    phase_max_cu: [u64; 11],
    phase_total_cu: [u64; 11],
}

fn drive_olab_to_completion(
    h: &mut SvmHarness,
    state_addr: &Address,
    proof_addr: &Address,
    max_steps: usize,
) -> OlabRunStats {
    let mut stats = OlabRunStats {
        steps: 0,
        peak_cu: 0,
        total_cu: 0,
        phase_counts: [0; 11],
        phase_max_cu: [0; 11],
        phase_total_cu: [0; 11],
    };

    for _ in 0..max_steps {
        let acc = h.svm.get_account(state_addr).expect("state exists");
        if acc.data[OFF_VERIFIED] == 1 {
            break;
        }
        let phase = acc.data[OFF_PHASE];
        let budget = budget_for_phase(phase);
        // Zero `RequestHeapFrame` instruction! Program has `no_allocator!()` (0 B heap!).
        let ixs = [
            ix_set_compute_unit_limit(1_000_000),
            ix_step_olab(&h.program_id, state_addr, proof_addr, budget),
        ];
        let cu = h.send_tx(&ixs);
        assert!(
            cu <= 1_000_000,
            "Phase {} exceeded 1.0M CU/tx cap: {} CU (budget={})",
            phase_name(phase),
            cu,
            budget
        );
        stats.steps += 1;
        stats.total_cu += cu;
        if cu > stats.peak_cu {
            stats.peak_cu = cu;
        }
        let p_idx = (phase as usize).min(10);
        stats.phase_counts[p_idx] += 1;
        stats.phase_total_cu[p_idx] += cu;
        if cu > stats.phase_max_cu[p_idx] {
            stats.phase_max_cu[p_idx] = cu;
        }
    }

    let acc = h.svm.get_account(state_addr).expect("state exists");
    assert_eq!(acc.data[OFF_VERIFIED], 1, "OuterLab verification did not complete");
    assert_eq!(acc.data[OFF_PHASE], PHASE_VERIFIED);
    let recorded_steps = u32::from_le_bytes(acc.data[OFF_STEP_COUNT..OFF_STEP_COUNT + 4].try_into().unwrap());
    assert_eq!(recorded_steps as usize, stats.steps);
    stats
}

fn print_phase_breakdown(label: &str, stats: &OlabRunStats) {
    println!(
        "=== [{label}] COMPLETE: {} steps | peak={} CU/tx | total={} CU ===",
        stats.steps, stats.peak_cu, stats.total_cu
    );
    for p in 0..10 {
        if stats.phase_counts[p] > 0 {
            println!(
                "  {:<16} steps={:>4} | max={:>9} CU | avg={:>9} CU | total={:>11} CU",
                phase_name(p as u8),
                stats.phase_counts[p],
                stats.phase_max_cu[p],
                stats.phase_total_cu[p] / stats.phase_counts[p] as u64,
                stats.phase_total_cu[p]
            );
        }
    }
}

#[test]
fn e2e_zero_copy_pda_r1_in_sbf() {
    let mut h = SvmHarness::new();
    let (proof_addr, proof_rent, upload_txs, upload_cu) = h.upload_buffer("r1-proof", FIXTURE_OLAB_R1);
    let state_space = required_state_size_for_proof(FIXTURE_OLAB_R1).unwrap();
    let (state_addr, state_rent, alloc_cu) = h.alloc_derived_account("r1-state", state_space);

    let pk = h.payer.pubkey();
    let init_cu = h.send_tx(&[
        ix_set_compute_unit_limit(1_000_000),
        ix_init_olab_standalone(&h.program_id, &state_addr, &proof_addr, &pk),
    ]);
    let stats = drive_olab_to_completion(&mut h, &state_addr, &proof_addr, 128);
    print_phase_breakdown("Ring71+OuterLab r1 (n0=16)", &stats);
    println!(
        "  r1 upload: {} txs ({} CU) | state={} B | alloc={} CU | init={} CU",
        upload_txs, upload_cu, state_space, alloc_cu, init_cu
    );
    assert!(init_cu < 1_000_000);
    assert!(stats.peak_cu < 1_000_000);

    // Verify 100% rent reclamation!
    h.close_and_verify_rent_reclaimed(&state_addr, state_rent);
    h.close_and_verify_rent_reclaimed(&proof_addr, proof_rent);
}

#[test]
fn e2e_zero_copy_pda_r2_n0_900_in_sbf() {
    let mut h = SvmHarness::new();
    let t0 = Instant::now();
    let (proof_addr, proof_rent, upload_txs, upload_cu) = h.upload_buffer("r2-proof", FIXTURE_OLAB_R2);
    let state_space = required_state_size_for_proof(FIXTURE_OLAB_R2).unwrap();
    let (state_addr, state_rent, alloc_cu) = h.alloc_derived_account("r2-state", state_space);

    let pk = h.payer.pubkey();
    let init_cu = h.send_tx(&[
        ix_set_compute_unit_limit(1_000_000),
        ix_init_olab_standalone(&h.program_id, &state_addr, &proof_addr, &pk),
    ]);
    assert!(init_cu < 1_000_000, "r2 init exceeded 1.0M CU: {init_cu}");

    let stats = drive_olab_to_completion(&mut h, &state_addr, &proof_addr, 2500);
    let elapsed = t0.elapsed();
    print_phase_breakdown("Ring71+OuterLab r2 FULL-SCALE (n0=900, 50,492 B)", &stats);
    println!(
        "  r2 upload: {} txs ({} CU) | state_pda={} B ({:.1} KiB, 0 B SBF heap!) | alloc={} CU | init={} CU | wall={:.2}s",
        upload_txs,
        upload_cu,
        state_space,
        state_space as f64 / 1024.0,
        alloc_cu,
        init_cu,
        elapsed.as_secs_f64()
    );
    assert!(stats.peak_cu < 1_000_000);

    let close_state_cu = h.close_and_verify_rent_reclaimed(&state_addr, state_rent);
    let close_proof_cu = h.close_and_verify_rent_reclaimed(&proof_addr, proof_rent);
    println!(
        "  r2 100% rent reclaimed: state={} lamports ({} CU), proof={} lamports ({} CU)",
        state_rent, close_state_cu, proof_rent, close_proof_cu
    );
}

#[test]
fn e2e_batched_ptq1_sumcheck_20_and_28_rounds_in_sbf() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    // 1. REAL DENSE 20-round `Ext5` Batched PTQ1_0 Sumcheck: P=4 projections, K=512, N=512 (2^20 = 1,048,576 weights!), M=16 users!
    let t_gen = Instant::now();
    let (v_p, v_m, v_k, v_n) = (2u8, 4u8, 9u8, 9u8);
    let total_w = 1usize << (v_p + v_k + v_n);
    let mut st = 0xCAFE_BABE_1234_5678u64;
    let weights_i64: Vec<i64> = (0..total_w)
        .map(|_| {
            st = st
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((st >> 33) % 3) as i64 - 1
        })
        .collect();
    let batch20 = DenseBatchMatmul::generate(v_p, v_m, v_k, v_n, 16, &weights_i64, 42);
    let t_prove = Instant::now();
    let bundle20 = prove_batch_sumcheck_dense([0xAAu8; 32], &weights_i64, &batch20);
    let prove20_ms = t_prove.elapsed().as_secs_f64() * 1000.0;
    let gen20_ms = t_gen.elapsed().as_secs_f64() * 1000.0;

    let (pf20_addr, pf20_rent, up20_txs, _) = h.upload_buffer("sc20-pf", &bundle20.proof_bytes);
    let (sc20_addr, sc20_rent, _) = h.alloc_derived_account("sc20-st", BPSC_STATE_LEN);
    let cu20 = h.send_tx(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &sc20_addr, &pf20_addr, &pk, &bundle20.statement),
    ]);
    let acc20 = h.svm.get_account(&sc20_addr).unwrap();
    assert_eq!(acc20.data[SC_OFF_VERIFIED], 1);
    println!(
        "[CU] 20-round DENSE PTQ1_0 Sumcheck (4x512x512 = 1.05M weights, 16 users): proof={} B ({} up txs) | SBF={} CU | prove={:.1}ms (total {:.1}ms)",
        bundle20.proof_bytes.len(),
        up20_txs,
        cu20,
        prove20_ms,
        gen20_ms
    );
    assert!(
        cu20 < 150_000,
        "20-round Sumcheck must verify in < 150k CU, got {cu20}"
    );
    h.close_and_verify_rent_reclaimed(&sc20_addr, sc20_rent);
    h.close_and_verify_rent_reclaimed(&pf20_addr, pf20_rent);

    // 2. REAL 28-round 27B-scale `Ext5` Batched PTQ1_0 Sumcheck: P=16 projections x 4096 x 4096 (2^28 = 268.4M weights!), 256 concurrent users!
    let t_p28 = Instant::now();
    let bundle28 = prove_batch_sumcheck_large_tiled(4, 8, 12, 12, 256, [0xBBu8; 32], 99);
    let prove28_ms = t_p28.elapsed().as_secs_f64() * 1000.0;

    let (pf28_addr, pf28_rent, up28_txs, _) = h.upload_buffer("sc28-pf", &bundle28.proof_bytes);
    let (sc28_addr, sc28_rent, _) = h.alloc_derived_account("sc28-st", BPSC_STATE_LEN);
    let cu28 = h.send_tx(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &sc28_addr, &pf28_addr, &pk, &bundle28.statement),
    ]);
    let acc28 = h.svm.get_account(&sc28_addr).unwrap();
    assert_eq!(acc28.data[SC_OFF_VERIFIED], 1);
    println!(
        "[CU] 28-round 27B-scale PTQ1_0 Sumcheck (16x4096x4096 = 268.4M weights, 256 users): proof={} B ({} up txs) | SBF={} CU | prove={:.1}ms",
        bundle28.proof_bytes.len(),
        up28_txs,
        cu28,
        prove28_ms
    );
    assert!(
        cu28 < 150_000,
        "28-round Sumcheck must verify in < 150k CU, got {cu28}"
    );
    h.close_and_verify_rent_reclaimed(&sc28_addr, sc28_rent);
    h.close_and_verify_rent_reclaimed(&pf28_addr, pf28_rent);
}

#[test]
fn e2e_chained_ptq1_sumcheck_and_static_weight_ring71_opening_in_sbf() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    // P=4 projections x K=32 x N=32 => 4,096 PTQ1_0 weights => n0 = 59 Ring71 elements!
    // Batch of M=4 concurrent user rows (total 16 matmul rows across 4 projections; 512 entries/matrix for 1-tx exact IO MLE check!).
    let (v_p, v_m, v_k, v_n) = (2u8, 2u8, 5u8, 5u8);
    let crs_seed = [0x42u8; 32];

    let t_commit = Instant::now();
    let static_w = StaticWeightCommitment::generate_ptq1(v_p, v_k, v_n, crs_seed, 7);
    let commit_ms = t_commit.elapsed().as_secs_f64() * 1000.0;

    let batch = DenseBatchMatmul::generate(v_p, v_m, v_k, v_n, 4, &static_w.weights_i64, 101);
    let t_sc = Instant::now();
    let sc_bundle = prove_batch_sumcheck_dense(
        static_w.weight_commit_root,
        &static_w.weights_i64,
        &batch,
    );
    let sc_ms = t_sc.elapsed().as_secs_f64() * 1000.0;

    let t_open = Instant::now();
    let open_proof = static_w.prove_opening(&sc_bundle.r_pt, sc_bundle.w_eval);
    let open_ms = t_open.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[PROVER] Static PTQ1_0 (4x32x32, n0={}, rounds={}): static_commit={:.1}ms | sumcheck={:.1}ms ({} B) | ring71_open={:.1}ms ({} B)",
        static_w.plan.n0,
        static_w.plan.n_rounds,
        commit_ms,
        sc_ms,
        sc_bundle.proof_bytes.len(),
        open_ms,
        open_proof.len()
    );

    // 1. Verify Batched Sumcheck in SBF (< 150k CU!).
    let (sc_pf_addr, sc_pf_rent, _, _) = h.upload_buffer("ch-sc-pf", &sc_bundle.proof_bytes);
    let (sc_st_addr, sc_st_rent, _) = h.alloc_derived_account("ch-sc-st", BPSC_STATE_LEN);
    let sc_cu = h.send_tx(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &sc_st_addr, &sc_pf_addr, &pk, &sc_bundle.statement),
    ]);
    assert!(sc_cu < 150_000, "chained sumcheck CU too high: {sc_cu}");

    // 2. Verify exact IO matrices `(B_c, Y_c, Z_wrap)` against committed roots + Sumcheck boundary evals!
    // (Use a compact sub-case or check IO directly — 4*16*32 = 2,048 entries each = 49,152 B total, takes 1 tx in SBF!)
    let io_bytes = batch.pack_io_bytes();
    let (io_addr, io_rent, _, _) = h.upload_buffer("ch-io-buf", &io_bytes);
    let io_cu = h.send_tx(&[
        ix_set_compute_unit_limit(1_400_000),
        ix_verify_io_matrices(&h.program_id, &sc_st_addr, &io_addr),
    ]);
    let sc_acc = h.svm.get_account(&sc_st_addr).unwrap();
    assert_eq!(sc_acc.data[SC_OFF_VERIFIED], 1);
    assert_eq!(sc_acc.data[SC_OFF_IO_VERIFIED], 1);
    println!(
        "[CU] Chained PTQ1_0 Sumcheck: verify_sc={} CU | verify_io ({} B exact MLEs)={} CU",
        sc_cu,
        io_bytes.len(),
        io_cu
    );

    // 3. Chain directly into Zero-Copy PDA `Ring71 + OuterLab` static-weight opening verifier!
    let (op_pf_addr, op_pf_rent, op_up_txs, _) = h.upload_buffer("ch-op-pf", &open_proof);
    let op_space = required_state_size_for_proof(&open_proof).unwrap();
    let (op_st_addr, op_st_rent, _) = h.alloc_derived_account("ch-op-st", op_space);
    let chain_cu = h.send_tx(&[
        ix_set_compute_unit_limit(1_000_000),
        ix_chain_sumcheck_to_olab(&h.program_id, &op_st_addr, &sc_st_addr, &op_pf_addr, &pk),
    ]);
    assert!(chain_cu < 1_000_000, "chain init exceeded 1.0M CU: {chain_cu}");

    let stats = drive_olab_to_completion(&mut h, &op_st_addr, &op_pf_addr, 500);
    print_phase_breakdown("Chained Static-Weight Ring71 Opening (n0=59)", &stats);
    println!(
        "  chain_init={} CU | open_proof={} B ({} up txs) | op_state={} B",
        chain_cu,
        open_proof.len(),
        op_up_txs,
        op_space
    );

    // Reclaim 100% rent across ALL temporary accounts!
    h.close_and_verify_rent_reclaimed(&op_st_addr, op_st_rent);
    h.close_and_verify_rent_reclaimed(&op_pf_addr, op_pf_rent);
    h.close_and_verify_rent_reclaimed(&io_addr, io_rent);
    h.close_and_verify_rent_reclaimed(&sc_st_addr, sc_st_rent);
    h.close_and_verify_rent_reclaimed(&sc_pf_addr, sc_pf_rent);
}

#[test]
fn e2e_chained_ptq1_4x128x128_n0_937_in_sbf() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    // 4 projections x 128 x 128 PTQ1_0 blocks (65,536 ternary + group-scaled weights => n0 = 937
    // Ring71 elems — larger than r2's n0=900! — committed ONCE statically!),
    // batched across M = 16 concurrent users (64 total matmul rows)!
    let (v_p, v_m, v_k, v_n) = (2u8, 4u8, 7u8, 7u8);
    let crs_seed = [0x99u8; 32];

    let t_commit = Instant::now();
    let static_w = StaticWeightCommitment::generate_ptq1(v_p, v_k, v_n, crs_seed, 2026);
    let commit_ms = t_commit.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(static_w.plan.n0, 937);

    let batch = DenseBatchMatmul::generate(v_p, v_m, v_k, v_n, 16, &static_w.weights_i64, 303);
    let t_sc = Instant::now();
    let sc_bundle = prove_batch_sumcheck_dense(
        static_w.weight_commit_root,
        &static_w.weights_i64,
        &batch,
    );
    let sc_ms = t_sc.elapsed().as_secs_f64() * 1000.0;

    let t_open = Instant::now();
    let open_proof = static_w.prove_opening(&sc_bundle.r_pt, sc_bundle.w_eval);
    let open_ms = t_open.elapsed().as_secs_f64() * 1000.0;
    println!(
        "[PROVER] Full 4x128x128 PTQ1_0 (65,536 weights, n0={}, rounds={}): static_commit={:.1}ms | sumcheck={:.1}ms ({} B) | ring71_open={:.1}ms ({} B)",
        static_w.plan.n0,
        static_w.plan.n_rounds,
        commit_ms,
        sc_ms,
        sc_bundle.proof_bytes.len(),
        open_ms,
        open_proof.len()
    );

    let (sc_pf_addr, sc_pf_rent, _, _) = h.upload_buffer("t937-sc-pf", &sc_bundle.proof_bytes);
    let (sc_st_addr, sc_st_rent, _) = h.alloc_derived_account("t937-sc-st", BPSC_STATE_LEN);
    let sc_cu = h.send_tx(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &sc_st_addr, &sc_pf_addr, &pk, &sc_bundle.statement),
    ]);
    assert!(sc_cu < 150_000);

    let (op_pf_addr, op_pf_rent, op_up_txs, _) = h.upload_buffer("t937-op-pf", &open_proof);
    let op_space = required_state_size_for_proof(&open_proof).unwrap();
    let (op_st_addr, op_st_rent, _) = h.alloc_derived_account("t937-op-st", op_space);
    let chain_cu = h.send_tx(&[
        ix_set_compute_unit_limit(1_000_000),
        ix_chain_sumcheck_to_olab(&h.program_id, &op_st_addr, &sc_st_addr, &op_pf_addr, &pk),
    ]);
    assert!(chain_cu < 1_000_000);

    let stats = drive_olab_to_completion(&mut h, &op_st_addr, &op_pf_addr, 2500);
    print_phase_breakdown("Chained 4x128x128 PTQ1_0 Opening (n0=937)", &stats);
    println!(
        "  sc_cu={} CU | chain_init={} CU | open_proof={} B ({} up txs) | op_state={} B ({:.1} KiB)",
        sc_cu,
        chain_cu,
        open_proof.len(),
        op_up_txs,
        op_space,
        op_space as f64 / 1024.0
    );

    h.close_and_verify_rent_reclaimed(&op_st_addr, op_st_rent);
    h.close_and_verify_rent_reclaimed(&op_pf_addr, op_pf_rent);
    h.close_and_verify_rent_reclaimed(&sc_st_addr, sc_st_rent);
    h.close_and_verify_rent_reclaimed(&sc_pf_addr, sc_pf_rent);
}

#[test]
fn rejects_unauthorized_rent_close() {
    let mut h = SvmHarness::new();
    let (proof_addr, proof_rent, _, _) = h.upload_buffer("auth-pf", FIXTURE_OLAB_R1);
    let attacker = Keypair::new();
    h.svm.airdrop(&attacker.pubkey(), 1_000_000_000).unwrap();

    h.svm.expire_blockhash();
    let bh = h.svm.latest_blockhash();
    let bad_close = ix_close_account(
        &h.program_id,
        &proof_addr,
        &attacker.pubkey(),
        &attacker.pubkey(),
    );
    let msg = Message::new_with_blockhash(&[bad_close], Some(&attacker.pubkey()), &bh);
    let tx = Transaction::new(&[&attacker], msg, bh);
    let err = h
        .svm
        .send_transaction(tx)
        .expect_err("attacker must not close authority account");
    println!("[NEG] rejects_unauthorized_rent_close -> {:?}", err.err);

    // Legitimate authority still reclaims 100% rent!
    h.close_and_verify_rent_reclaimed(&proof_addr, proof_rent);
}

#[test]
fn benchmark_amortized_cost_1_16_64_256_users() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    // Measure 28-round 27B-scale Sumcheck CU across 1, 16, 64, 256 concurrent users!
    // Plus full-scale `r2` (`n0 = 900`) Zero-Copy PDA verification cost amortized across the batch!
    let (r2_pf_addr, r2_pf_rent, r2_up_txs, r2_up_cu) = h.upload_buffer("am-r2-pf", FIXTURE_OLAB_R2);
    let r2_space = required_state_size_for_proof(FIXTURE_OLAB_R2).unwrap();
    let (r2_st_addr, r2_st_rent, r2_alloc_cu) = h.alloc_derived_account("am-r2-st", r2_space);
    let r2_init_cu = h.send_tx(&[
        ix_set_compute_unit_limit(1_000_000),
        ix_init_olab_standalone(&h.program_id, &r2_st_addr, &r2_pf_addr, &pk),
    ]);
    let r2_stats = drive_olab_to_completion(&mut h, &r2_st_addr, &r2_pf_addr, 2500);
    let r2_close_cu = h.close_and_verify_rent_reclaimed(&r2_st_addr, r2_st_rent)
        + h.close_and_verify_rent_reclaimed(&r2_pf_addr, r2_pf_rent);
    let r2_total_txs = r2_up_txs + 1 + 1 + r2_stats.steps + 2; // upload + alloc + init + steps + 2 closes
    let r2_total_cu = r2_up_cu + r2_alloc_cu + r2_init_cu + r2_stats.total_cu + r2_close_cu;

    println!("\n=== AMORTIZED ON-CHAIN COST TABLE (28-round 27B Sumcheck + Full r2 n0=900 Ring71 Opening) ===");
    println!("  Assumptions: Solana base fee = 5,000 lamports/tx, priority fee = 0 & 1,000 micro-lamports/CU, SOL = $150, net rent = $0.00 (100% reclaimed on close).");
    println!(
        "  r2 n0=900 opening totals: {} txs | {} total CU | peak {} CU/tx",
        r2_total_txs, r2_total_cu, r2_stats.peak_cu
    );
    println!(
        "{:>6} | {:>9} | {:>8} | {:>10} | {:>12} | {:>14} | {:>14}",
        "Users", "SC CU", "Tot Txs", "Total CU", "Batch $ (0pf)", "Per-User $ (0)", "Per-User $ (1k)"
    );
    println!("{}", "-".repeat(90));

    let sol_usd = 150.0f64;
    let lamports_per_sol = 1e9f64;

    for &(users, v_m) in &[(1u32, 0u8), (16, 4), (64, 6), (256, 8)] {
        let bundle = prove_batch_sumcheck_large_tiled(4, v_m, 12, 12, users, [0xCCu8; 32], users as u64);
        let seed_pf = format!("am-pf-{users}");
        let seed_st = format!("am-st-{users}");
        let (pf_addr, pf_rent, sc_up_txs, sc_up_cu) = h.upload_buffer(&seed_pf, &bundle.proof_bytes);
        let (st_addr, st_rent, sc_alloc_cu) = h.alloc_derived_account(&seed_st, BPSC_STATE_LEN);
        let sc_cu = h.send_tx(&[
            ix_set_compute_unit_limit(200_000),
            ix_verify_sumcheck_staged(&h.program_id, &st_addr, &pf_addr, &pk, &bundle.statement),
        ]);
        assert!(sc_cu < 150_000);
        let sc_close_cu = h.close_and_verify_rent_reclaimed(&st_addr, st_rent)
            + h.close_and_verify_rent_reclaimed(&pf_addr, pf_rent);

        let batch_txs = sc_up_txs + 1 + 1 + 2 + r2_total_txs;
        let batch_cu = sc_up_cu + sc_alloc_cu + sc_cu + sc_close_cu + r2_total_cu;

        let base_lamports = batch_txs as f64 * 5_000.0;
        let prio_lamports = batch_cu as f64 * 1_000.0 / 1_000_000.0; // 1,000 micro-lamports/CU
        let batch_usd_0 = (base_lamports / lamports_per_sol) * sol_usd;
        let per_user_usd_0 = batch_usd_0 / users as f64;
        let per_user_usd_1k = ((base_lamports + prio_lamports) / lamports_per_sol) * sol_usd / users as f64;

        println!(
            "{:>6} | {:>9} | {:>8} | {:>10} | ${:>11.5} | ${:>13.6} | ${:>13.6}",
            users, sc_cu, batch_txs, batch_cu, batch_usd_0, per_user_usd_0, per_user_usd_1k
        );
    }
}

// ---------------------------------------------------------------------------------------------
// REQUIRED NEGATIVE TESTS AGAINST COMPILED `.so` IN REAL AGAVE SBF (`LiteSVM`)

#[test]
fn rejects_corrupted_sumcheck_round_poly() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    let bundle = prove_batch_sumcheck_large_tiled(2, 4, 9, 9, 16, [0x11u8; 32], 555);
    let mut corrupted = bundle.proof_bytes.clone();
    // Flip LSB of round 0's `p(0)` limb 0 (stays canonical `< P`, breaks boundary equation!).
    corrupted[168] ^= 0x01;

    let (pf_addr, _, _, _) = h.upload_buffer("neg-sc-pf", &corrupted);
    let (st_addr, _, _) = h.alloc_derived_account("neg-sc-st", BPSC_STATE_LEN);
    let err = h.send_tx_err(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &st_addr, &pf_addr, &pk, &bundle.statement),
    ]);
    println!("[NEG] rejects_corrupted_sumcheck_round_poly -> {:?}", err.err);
    let acc = h.svm.get_account(&st_addr).unwrap();
    assert_eq!(acc.data[SC_OFF_VERIFIED], 0);
}

#[test]
fn rejects_forged_matmul_entry_in_batch() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    // Small dense PTQ1_0 batch: P=2, M=4, K=16, N=16 (n0 = 8 rings).
    let (v_p, v_m, v_k, v_n) = (1u8, 2u8, 4u8, 4u8);
    let static_w = StaticWeightCommitment::generate_ptq1(v_p, v_k, v_n, [0x22u8; 32], 77);
    let honest_batch = DenseBatchMatmul::generate(v_p, v_m, v_k, v_n, 4, &static_w.weights_i64, 88);

    // Forge ONE SINGLE entry in `Y_c` (`Y_c[0] += 1 mod p61`)!
    let mut forged_batch = DenseBatchMatmul {
        v_p,
        v_m,
        v_k,
        v_n,
        num_users: honest_batch.num_users,
        b_c: honest_batch.b_c.clone(),
        y_c: honest_batch.y_c.clone(),
        z_wrap: honest_batch.z_wrap.clone(),
    };
    forged_batch.y_c[0] = forged_batch.y_c[0] + Fp::ONE;

    // Attack A: Submit forged IO matrices against the honest Sumcheck session -> MUST REJECT!
    let honest_bundle = prove_batch_sumcheck_dense(
        static_w.weight_commit_root,
        &static_w.weights_i64,
        &honest_batch,
    );
    let (h_pf_addr, _, _, _) = h.upload_buffer("neg-fm-hpf", &honest_bundle.proof_bytes);
    let (h_st_addr, _, _) = h.alloc_derived_account("neg-fm-hst", BPSC_STATE_LEN);
    h.send_tx(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &h_st_addr, &h_pf_addr, &pk, &honest_bundle.statement),
    ]);
    let (forged_io_addr, _, _, _) = h.upload_buffer("neg-fm-io", &forged_batch.pack_io_bytes());
    let err_a = h.send_tx_err(&[
        ix_set_compute_unit_limit(1_000_000),
        ix_verify_io_matrices(&h.program_id, &h_st_addr, &forged_io_addr),
    ]);
    println!("[NEG] rejects_forged_matmul_entry_in_batch (Attack A: forged IO vs honest proof) -> {:?}", err_a.err);

    // Attack B: Re-run the Sumcheck prover on the FORGED `Y_c` (so `batch_y_root` and `y_eval` match
    // the forged matrix!) against the HONEST weights `W` -> initial claim `C_0 != sum B_c W`, so
    // the SBF Sumcheck verifier itself MUST REJECT on the boundary equation!
    let forged_bundle = prove_batch_sumcheck_dense(
        static_w.weight_commit_root,
        &static_w.weights_i64,
        &forged_batch,
    );
    let (f_pf_addr, _, _, _) = h.upload_buffer("neg-fm-fpf", &forged_bundle.proof_bytes);
    let (f_st_addr, _, _) = h.alloc_derived_account("neg-fm-fst", BPSC_STATE_LEN);
    let err_b = h.send_tx_err(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &f_st_addr, &f_pf_addr, &pk, &forged_bundle.statement),
    ]);
    println!("[NEG] rejects_forged_matmul_entry_in_batch (Attack B: re-proved forged Y_c vs honest W) -> {:?}", err_b.err);
    let acc_b = h.svm.get_account(&f_st_addr).unwrap();
    assert_eq!(acc_b.data[SC_OFF_VERIFIED], 0);
}

#[test]
fn rejects_wrong_static_weight_commitment() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    let (v_p, v_m, v_k, v_n) = (1u8, 2u8, 4u8, 4u8);
    let crs_seed = [0x33u8; 32];
    let honest_w = StaticWeightCommitment::generate_ptq1(v_p, v_k, v_n, crs_seed, 123);

    // Construct a rival weight matrix `W'` differing by ONE single trit!
    let mut rival_weights = honest_w.weights_i64.clone();
    rival_weights[0] = if rival_weights[0] == 1 { -1 } else { 1 };
    let rival_w = StaticWeightCommitment::from_weights(v_p, v_k, v_n, rival_weights, crs_seed);
    assert_ne!(honest_w.weight_commit_root, rival_w.weight_commit_root);

    // Prove Sumcheck truthfully against `rival_w`, claiming `honest_w.weight_commit_root` as the registered model!
    let batch = DenseBatchMatmul::generate(v_p, v_m, v_k, v_n, 4, &rival_w.weights_i64, 456);
    let sc_bundle = prove_batch_sumcheck_dense(
        honest_w.weight_commit_root, // registered root is HONEST W!
        &rival_w.weights_i64,        // prover ran matmul on RIVAL W'!
        &batch,
    );
    // Prover generates opening proof for `rival_w` (whose round-0 `t_msg` commits `rival_w`, NOT `honest_w`!).
    let rival_open_proof = rival_w.prove_opening(&sc_bundle.r_pt, sc_bundle.w_eval);

    let (sc_pf_addr, _, _, _) = h.upload_buffer("neg-wc-scpf", &sc_bundle.proof_bytes);
    let (sc_st_addr, _, _) = h.alloc_derived_account("neg-wc-scst", BPSC_STATE_LEN);
    h.send_tx(&[
        ix_set_compute_unit_limit(200_000),
        ix_verify_sumcheck_staged(&h.program_id, &sc_st_addr, &sc_pf_addr, &pk, &sc_bundle.statement),
    ]);

    let (op_pf_addr, _, _, _) = h.upload_buffer("neg-wc-oppf", &rival_open_proof);
    let op_space = required_state_size_for_proof(&rival_open_proof).unwrap();
    let (op_st_addr, _, _) = h.alloc_derived_account("neg-wc-opst", op_space);

    // Chaining into `Ring71 + OuterLab` MUST REJECT immediately with `WrongStaticCommitment` (`Custom(110)`)!
    let err = h.send_tx_err(&[
        ix_set_compute_unit_limit(1_000_000),
        ix_chain_sumcheck_to_olab(&h.program_id, &op_st_addr, &sc_st_addr, &op_pf_addr, &pk),
    ]);
    println!("[NEG] rejects_wrong_static_weight_commitment -> {:?}", err.err);
    let acc = h.svm.get_account(&op_st_addr).unwrap();
    assert_eq!(acc.data[OFF_VERIFIED], 0);
}

#[test]
fn rejects_flipped_r2_proof_byte() {
    let mut h = SvmHarness::new();
    let pk = h.payer.pubkey();

    // Flip ONE single byte inside the REAL `tests/fixtures/ring71_outer_lab_r2.bin` (`50,492 B`, `n0 = 900`)!
    // Flip inside Round 0's outer commitment `u_1` (offset 900, well inside raw proof bytes after 833 B header!).
    let mut tampered = FIXTURE_OLAB_R2.to_vec();
    tampered[900] ^= 0x01;

    let (proof_addr, _, _, _) = h.upload_buffer("neg-r2-pf", &tampered);
    let state_space = required_state_size_for_proof(&tampered).unwrap();
    let (state_addr, _, _) = h.alloc_derived_account("neg-r2-st", state_space);

    // Init succeeds (header intact), then stepping through verification MUST REJECT before `verified == 1`!
    h.svm.expire_blockhash();
    let bh = h.svm.latest_blockhash();
    let init_msg = Message::new_with_blockhash(
        &[
            ix_set_compute_unit_limit(1_000_000),
            ix_init_olab_standalone(&h.program_id, &state_addr, &proof_addr, &pk),
        ],
        Some(&pk),
        &bh,
    );
    let init_tx = Transaction::new(&[&h.payer], init_msg, bh);
    let init_res = h.svm.send_transaction(init_tx);

    if let Err(e) = init_res {
        println!("[NEG] rejects_flipped_r2_proof_byte rejected at init -> {:?}", e.err);
        return;
    }

    let mut rejected = false;
    for step in 0..2000 {
        let acc = h.svm.get_account(&state_addr).unwrap();
        assert_eq!(
            acc.data[OFF_VERIFIED], 0,
            "tampered r2 proof must NEVER verify!"
        );
        let phase = acc.data[OFF_PHASE];
        let budget = budget_for_phase(phase);
        h.svm.expire_blockhash();
        let bh = h.svm.latest_blockhash();
        let msg = Message::new_with_blockhash(
            &[
                ix_set_compute_unit_limit(1_000_000),
                ix_step_olab(&h.program_id, &state_addr, &proof_addr, budget),
            ],
            Some(&pk),
            &bh,
        );
        let tx = Transaction::new(&[&h.payer], msg, bh);
        if let Err(e) = h.svm.send_transaction(tx) {
            println!(
                "[NEG] rejects_flipped_r2_proof_byte rejected at step #{step} (phase={}) -> {:?}",
                phase_name(phase),
                e.err
            );
            rejected = true;
            break;
        }
    }
    assert!(rejected, "tampered r2 proof was not rejected!");
    let acc = h.svm.get_account(&state_addr).unwrap();
    assert_eq!(acc.data[OFF_VERIFIED], 0);
}

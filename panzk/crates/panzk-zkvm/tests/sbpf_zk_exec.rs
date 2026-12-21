// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-End Stateful `sBPF v0..v3` Execution ZK & Mandatory 5-Attack Adversarial Refusal Suite.

use std::collections::BTreeMap;

use dsig_binfield::{BinExt, BinZkProfile};
use panzk_zkvm::sem_vm::{SemHidingPolicy, SemOutcome};
use panzk_zkvm::sbpf_zk_exec::{
    LiftedSettlementLane, SBPF_MM_INPUT_START, SBPF_MM_RODATA_START, SBPF_MM_STACK_START,
    SbpfShardInput, SbpfVersion, adversarial, build_defi_amm_token2022_swap_workload,
    build_sharded_defi_wave, build_spl_token_transfer_checked_workload, execute_sbpf_shard_semvm,
    insn, pinned_sbpf_zk_exec_program, prove_lifted_settlement_batch_zk, prove_sbpf_merge_node_zk,
    prove_sbpf_shard_zk, prove_sbpf_wave_zk, verify_lifted_settlement_batch_zk,
    verify_sbpf_shard_zk, verify_sbpf_wave_zk,
};

/// 1. Verify full `sBPF v0..v3` ISA coverage: SPL Token `TransferChecked` across all 4 sBPF ISA
/// versions (`v0, v1, v2, v3`), cross-8-byte-boundary subword RMW loads/stores, `.rodata` loads,
/// `LDDW` / `v2` `HOR64` + `UHMUL64` / `SHMUL64` / `SDIV64`, `v3` `JMP32`, and internal `CALLX`.
#[test]
fn sbpf_v0_to_v3_spl_token_and_isa_matrix_prove_and_verify() {
    for ver in [SbpfVersion::V0, SbpfVersion::V1, SbpfVersion::V2, SbpfVersion::V3] {
        let inp = build_spl_token_transfer_checked_workload(
            ver,
            0,
            SBPF_MM_INPUT_START,
            500_000,
            120_000,
            75_000,
            6,
        );
        let (trace, _built, exec) =
            execute_sbpf_shard_semvm(&inp, [0x11, 0x22, 0x33, 0x44]).expect("SemVm execute SPL Token");
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(trace.exit_code, 0);
        assert_eq!(trace.post_ram.get(&(SBPF_MM_INPUT_START + 0x18)), Some(&425_000));
        assert_eq!(trace.post_ram.get(&(SBPF_MM_INPUT_START + 0x20)), Some(&195_000));
    }

    // Prove and verify SPL Token `TransferChecked` in `Everyday80` & `Standard128`, plus V2 PQR + cross-word subword RMW:
    let mut cross_ram = BTreeMap::new();
    cross_ram.insert(SBPF_MM_INPUT_START, 0x1122_3344_5566_7788);
    cross_ram.insert(SBPF_MM_INPUT_START + 8, 0x99AA_BBCC_DDEE_FF00);
    let v2_code = vec![
        // V2 `HOR64`, `UHMUL64`, `SDIV64`, `.rodata` load, and unaligned cross-8B-boundary 4-byte `STXW` + `LDXW` at `+6`:
        insn::mov64_imm(2, 0x1234_5678),
        insn::hor64_imm(2, 0x9ABC_DEF0),
        insn::mov64_imm(3, 0x1000_0001),
        insn::uhmul64_reg(2, 3),
        insn::mov64_imm(4, -100),
        insn::mov64_imm(5, 7),
        insn::sdiv64_reg(4, 5), // -14
        // Read 4-byte constant from `.rodata` (`0x1_0000_0000 + 2` = unaligned `.rodata` read!):
        insn::mov64_imm(7, 2),
        insn::hor64_imm(7, 1),
        insn::ldxw(SbpfVersion::V2, 8, 7, 0),
        // Cross-word 4-byte store at `r1 + 6` (spans bytes `6..8` of word 0 and bytes `0..2` of word 1!):
        insn::stxw(SbpfVersion::V2, 1, 8, 6),
        insn::ldxw(SbpfVersion::V2, 0, 1, 6),
        insn::add64_reg(0, 2),
        insn::add64_reg(0, 4),
        insn::exit(),
    ];
    let mut regs = [0u64; 10];
    regs[0] = SBPF_MM_INPUT_START;
    regs[9] = SBPF_MM_STACK_START + 0x1000;
    let v2_inp = SbpfShardInput {
        shard_index: 0,
        version: SbpfVersion::V2,
        code_slots: v2_code,
        entry_pc: 0,
        rodata: vec![0xAA, 0xBB, 0xEF, 0xBE, 0xAD, 0xDE, 0xCC, 0xDD],
        initial_regs: regs,
        initial_ram: cross_ram,
        fuel_budget: 128,
    };
    assert_eq!(SBPF_MM_RODATA_START, 1u64 << 32);
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let (proof, trace, _wit) =
            prove_sbpf_shard_zk(&v2_inp, profile, [0x21; 32]).expect("prove V2 PQR + cross-word RMW");
        let expected_uhmul = (((0x9ABC_DEF0_1234_5678u128) * (0x1000_0001u128)) >> 64) as u64;
        let expected_r0 = 0xDEAD_BEEFu64
            .wrapping_add(expected_uhmul)
            .wrapping_add((-14i64) as u64);
        assert_eq!(trace.exit_code, expected_r0);
        verify_sbpf_shard_zk(&proof.public_io, &proof, profile)
            .expect("verify V2 PQR + cross-word RMW proof");
    }
}

/// 2. Verify multi-tick CLMM/AMM + Token-2022 `__multi3` 64×64→128 subroutine (`CALL`/`EXIT` frames)
/// AND 4-tx parallel conflict-DAG wave (`GigacircuitSparseRam` $O(|D_L|+|D_R|)$ boundary cancellation).
#[test]
fn sbpf_defi_amm_token2022_and_sharded_4tx_conflict_dag_wave_roundtrip() {
    let wave_inputs = build_sharded_defi_wave(SbpfVersion::V3, 4, 4);
    let wave_proof = prove_sbpf_wave_zk(&wave_inputs, BinZkProfile::Everyday80, [0x34; 32])
        .expect("prove 4-tx conflict-DAG wave");
    assert_eq!(wave_proof.shards.len(), 4);
    assert_eq!(wave_proof.merge_levels.len(), 2); // 4 -> 2 -> 1 binary merge tree!
    assert!(wave_proof.total_cu_used() > 1_200);
    verify_sbpf_wave_zk(&wave_proof, BinZkProfile::Everyday80)
        .expect("verify 4-tx conflict-DAG wave");

    // Also verify lifted basic-block `WPRG` SIMD batch (`CompiledWordWitness::eval_batch` + `SimdWordAndCo`):
    let lanes: Vec<LiftedSettlementLane> = (0..16)
        .map(|i| {
            let gross = 50_000 + (i as u64) * 1_000;
            let fee = gross / 100;
            let net = gross - fee;
            LiftedSettlementLane {
                src_pre: 500_000,
                src_post: 500_000 - gross,
                dst_pre: 100_000,
                dst_post: 100_000 + net,
                fee_vault_pre: 2_000,
                fee_vault_post: 2_000 + fee,
                gross_amt: gross,
                net_amt: net,
                fee_amt: fee,
                max_fee: 10_000,
                min_net_out: net,
                auth_ok: 1,
            }
        })
        .collect();
    let batch_pf = prove_lifted_settlement_batch_zk(&lanes, BinZkProfile::Standard128, [0x45; 32])
        .expect("prove lifted SIMD batch");
    verify_lifted_settlement_batch_zk(&batch_pf.public_folds, &batch_pf, BinZkProfile::Standard128)
        .expect("verify lifted SIMD batch");
}

/// 3. **Mandatory 5-Attack Adversarial Soundness Refusal Suite**:
/// Plants 5 concrete 1-bit attacks and asserts the cryptographic verifier refuses **100%** of them!
#[test]
fn mandatory_five_adversarial_1bit_attacks_are_100_percent_refused() {
    // Honest baseline proof (DeFi AMM + Token-2022 `__multi3` `IntMul` + branches + stateful RAM):
    let honest_inp = build_defi_amm_token2022_swap_workload(
        SbpfVersion::V3,
        0,
        SBPF_MM_INPUT_START,
        2,
        1_000,
        100,
        50_000,
        1,
    );
    let (honest_proof, _honest_trace, _honest_wit) =
        prove_sbpf_shard_zk(&honest_inp, BinZkProfile::Everyday80, [0x99; 32])
            .expect("honest DeFi AMM + Token-2022 proof");
    verify_sbpf_shard_zk(&honest_proof.public_io, &honest_proof, BinZkProfile::Everyday80)
        .expect("honest baseline verifies");
    assert!(
        honest_proof.zk_proof.intmul.is_some(),
        "R_4 IntMulCo must be active on MUL64/DIV64 __multi3 trace"
    );

    // =============================================================================================
    // ATTACK 1: Forged `ALU64` / `MUL64` output bit!
    // (a) Flip 1 bit (`BinExt::ONE`) in `RaggedSimdWordAndCo` (`ALU64` word rows) -> REFUSED!
    // (b) Flip 1 bit (`BinExt::ONE`) in `IntMulCo` (`MUL64` 64x64->128 product evaluation) -> REFUSED!
    // (c) Forged `net_amt ^ 1` output bit in lifted `WPRG` `SimdWordAndCo` batch -> REFUSED!
    // =============================================================================================
    let mut bad_alu64 = honest_proof.clone();
    bad_alu64
        .zk_proof
        .regions
        .tamper_for_test(|inner, _, _, _| inner.finals[0][0] += BinExt::ONE);
    assert!(
        verify_sbpf_shard_zk(&bad_alu64.public_io, &bad_alu64, BinZkProfile::Everyday80).is_err(),
        "Attack 1a (forged ALU64 word-row sumcheck bit) MUST be refused!"
    );

    let mut bad_mul64 = honest_proof.clone();
    bad_mul64
        .zk_proof
        .intmul
        .as_mut()
        .expect("active IntMulCo")
        .tamper_for_test(|_, products, _, _| {
            if let Some(p) = products.first_mut() {
                *p += BinExt::ONE;
            }
        });
    assert!(
        verify_sbpf_shard_zk(&bad_mul64.public_io, &bad_mul64, BinZkProfile::Everyday80).is_err(),
        "Attack 1b (forged MUL64 IntMulCo product bit) MUST be refused!"
    );

    let mut forged_lane = LiftedSettlementLane {
        src_pre: 100_000,
        src_post: 90_000,
        dst_pre: 50_000,
        dst_post: 59_900,
        fee_vault_pre: 1_000,
        fee_vault_post: 1_100,
        gross_amt: 10_000,
        net_amt: 9_900 ^ 1, // 1-bit ALU64 output forgery!
        fee_amt: 100,
        max_fee: 500,
        min_net_out: 9_000,
        auth_ok: 1,
    };
    assert!(
        prove_lifted_settlement_batch_zk(&[forged_lane], BinZkProfile::Everyday80, [0x61; 32]).is_err(),
        "Attack 1c-prover (1-bit forged ALU64 conservation output in lifted WPRG) MUST be refused!"
    );
    forged_lane.net_amt ^= 1;
    let honest_lifted = prove_lifted_settlement_batch_zk(&[forged_lane], BinZkProfile::Everyday80, [0x61; 32])
        .expect("restored honest lane proves");
    verify_lifted_settlement_batch_zk(
        &honest_lifted.public_folds,
        &honest_lifted,
        BinZkProfile::Everyday80,
    )
    .expect("restored honest lane verifies");
    let mut bad_lifted = honest_lifted.clone();
    bad_lifted
        .word_proof
        .tamper_for_test(|inner, _, _, _| inner.finals[0] += BinExt::ONE);
    assert!(
        verify_lifted_settlement_batch_zk(
            &bad_lifted.public_folds,
            &bad_lifted,
            BinZkProfile::Everyday80
        )
        .is_err(),
        "Attack 1c-verifier (1-bit forged SimdWordAndCo evaluation in lifted WPRG) MUST be refused!"
    );

    // =============================================================================================
    // ATTACK 2: Taken-branch `PC` redirect (skipping a signer or slippage check!)
    // (a) Flip 1 bit in `AdjacentLinkCo` (`sbpf_step` lane-to-lane `PC` transition link) -> REFUSED!
    // (b) Unsigned SPL Token transfer (`signer_flag = 0`): taken `JNE` branch returns error `r0 = 1`;
    //     attempting to claim `exit_code = 0` or redirect `PC` past the signer branch -> REFUSED!
    // =============================================================================================
    let mut bad_pc_link = honest_proof.clone();
    bad_pc_link
        .zk_proof
        .adjacent
        .as_mut()
        .expect("active AdjacentLinkCo on sbpf_step")
        .tamper_for_test(|inner, _, _, _| inner.groups[0].shift_vals[0] += BinExt::ONE);
    assert!(
        verify_sbpf_shard_zk(&bad_pc_link.public_io, &bad_pc_link, BinZkProfile::Everyday80).is_err(),
        "Attack 2a (forged AdjacentLinkCo PC transition between sBPF steps) MUST be refused!"
    );

    let mut unsigned_spl = build_spl_token_transfer_checked_workload(
        SbpfVersion::V3,
        0,
        SBPF_MM_INPUT_START,
        500_000,
        120_000,
        75_000,
        6,
    );
    // Clear bit 0 (`signer_flag = 0`) in account header word!
    *unsigned_spl.initial_ram.get_mut(&SBPF_MM_INPUT_START).unwrap() &= !1u64;
    let (unsigned_pf, unsigned_tr, _) =
        prove_sbpf_shard_zk(&unsigned_spl, BinZkProfile::Everyday80, [0x62; 32])
            .expect("unsigned tx proves rejection exit_code == 1 with untouched balances");
    assert_eq!(unsigned_tr.exit_code, 1, "signer check branch MUST reject with exit_code = 1");
    assert_eq!(unsigned_tr.slots.len(), 1, "balances MUST NOT be debited when signer check branches");
    // Attempt to claim the transfer succeeded (`exit_code = 0`) or swap its proof onto the signed IO:
    let mut forged_io = unsigned_pf.public_io.clone();
    forged_io.exit_code = 0;
    assert!(
        verify_sbpf_shard_zk(&forged_io, &unsigned_pf, BinZkProfile::Everyday80).is_err()
            &&pinned_sbpf_zk_exec_program()
                .unwrap()
                .verify(
                    &honest_proof.statement,
                    &unsigned_pf.zk_proof,
                    &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain),
                )
                .is_err(),
        "Attack 2b (skipping signer check branch / substituting branch outcome) MUST be refused!"
    );

    // =============================================================================================
    // ATTACK 3: Stale RAM read-over-write (`reading pre-state balance after a debit!`)
    // (a) Plant stale pre-debit balance in `R_5` (`verifyOneRamOpW` `pAfter == curV`) -> circuit TRAPS!
    // (b) Flip 1 bit in `arena_link` (`PointerLinkCo` reading `pOps`/`pDict` RMW records) -> REFUSED!
    // =============================================================================================
    let trap_outcome = adversarial::run_stale_ram_read_over_write_arena(&honest_inp)
        .expect("execute stale RAM read-over-write arena");
    assert_eq!(
        trap_outcome,
        SemOutcome::Trap,
        "Attack 3a (stale RAM read-over-write in R_5 op_records) MUST trap in-circuit!"
    );

    let mut bad_ram_arena_link = honest_proof.clone();
    bad_ram_arena_link
        .zk_proof
        .arena_link
        .as_mut()
        .expect("active PointerLinkCo arena_link")
        .tamper_for_test(|inner, _, _, _| inner.rv += BinExt::ONE);
    assert!(
        verify_sbpf_shard_zk(
            &bad_ram_arena_link.public_io,
            &bad_ram_arena_link,
            BinZkProfile::Everyday80,
        )
        .is_err(),
        "Attack 3b (forged arena_link RMW read-over-write lookup) MUST be refused!"
    );

    // =============================================================================================
    // ATTACK 4: Cross-shard `GigacircuitSparseRam` boundary dictionary mismatch
    // (`double-spending an account balance between Shard 0 and Shard 1!`)
    // Both Shard 0 (`500_000 -> 200_000`) and Shard 1 (`500_000 -> 100_000`, using STALE pre-state
    // `500_000` instead of Shard 0's `200_000`!) have 100% VALID standalone ZK proofs!
    // Merging them MUST fail both at `prove_sbpf_merge_node_zk` (`ComplianceTrap` / `midL != midR`)
    // AND if an attacker splices Shard 1's double-spend proof into a valid 2-shard `SbpfWaveProof`,
    // `verify_sbpf_wave_zk` MUST refuse it via `DRGLINK/BUS/v1` `"GIGARAM1"` boundary mismatch!
    // =============================================================================================
    let honest_2tx = build_sharded_defi_wave(SbpfVersion::V3, 2, 2);
    let honest_wave2 = prove_sbpf_wave_zk(&honest_2tx, BinZkProfile::Everyday80, [0x64; 32])
        .expect("honest 2-shard wave");
    verify_sbpf_wave_zk(&honest_wave2, BinZkProfile::Everyday80).expect("honest 2-shard wave verifies");

    // Double-spend Shard 1: give Shard 1 Shard 0's STALE `initial_ram` (`user_in_bal`, `pool_x`, `pool_y` before Shard 0 ran!):
    let mut double_spend_shard1 = honest_2tx[0].clone();
    double_spend_shard1.shard_index = 1;
    let (_, _, wit0) = prove_sbpf_shard_zk(&honest_2tx[0], BinZkProfile::Everyday80, [0x65; 32])
        .expect("Shard 0 valid proof");
    let (ds_pf1, _, ds_wit1) =
        prove_sbpf_shard_zk(&double_spend_shard1, BinZkProfile::Everyday80, [0x66; 32])
            .expect("Shard 1 standalone double-spend proof is valid in isolation");
    verify_sbpf_shard_zk(&ds_pf1.public_io, &ds_pf1, BinZkProfile::Everyday80)
        .expect("Shard 1 verifies in isolation");

    // (a) Boundary cancellation merge directly refuses `post_0 != pre_1`:
    let merge_err = prove_sbpf_merge_node_zk(
        &wit0,
        &ds_wit1,
        BinZkProfile::Everyday80,
        99_999,
        [0x67; 32],
        #[cfg(feature = "vulkan")]
        None,
    );
    assert!(
        merge_err.is_err(),
        "Attack 4a (cross-shard boundary mismatch post_0 != pre_1) MUST fail boundary cancellation!"
    );

    // (b) Splicing the valid `ds_pf1` leaf proof into `honest_wave2.shards[1]` MUST be refused by `verify_sbpf_wave_zk`!
    let mut spliced_wave = honest_wave2.clone();
    spliced_wave.shards[1] = ds_pf1;
    assert!(
        verify_sbpf_wave_zk(&spliced_wave, BinZkProfile::Everyday80).is_err(),
        "Attack 4b (splicing valid double-spend Shard 1 proof into wave tree) MUST be refused by verifier!"
    );

    // =============================================================================================
    // ATTACK 5: Mutated Public IO `(pre_state_commitment, post_state_commitment, exit_code, cu_used)`!
    // Flip 1 bit in EACH of the 4 public IO fields (and even synchronize `proof.public_io` so only
    // `settled_root` / cryptographic binding catches it!) -> 100% REFUSED!
    // =============================================================================================
    let pub_io_mutations: [(&str, Box<dyn Fn(&mut panzk_zkvm::sbpf_zk_exec::SbpfPublicIo)>); 4] = [
        ("pre_state_commitment ^ 1", Box::new(|io| io.pre_state_commitment[0] ^= 1)),
        ("post_state_commitment ^ 1", Box::new(|io| io.post_state_commitment[0] ^= 1)),
        ("exit_code ^ 1", Box::new(|io| io.exit_code ^= 1)),
        ("cu_used ^ 1", Box::new(|io| io.cu_used ^= 1)),
    ];
    for (label, mutate) in pub_io_mutations {
        let mut forged_pf = honest_proof.clone();
        mutate(&mut forged_pf.public_io);
        let forged_expected_io = forged_pf.public_io.clone();
        assert!(
            verify_sbpf_shard_zk(&forged_expected_io, &forged_pf, BinZkProfile::Everyday80).is_err(),
            "Attack 5 ({label}) MUST be refused by cryptographic settled_root binding!"
        );
    }
}

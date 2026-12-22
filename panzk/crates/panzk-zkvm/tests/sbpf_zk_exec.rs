// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-End Stateful `sBPF v0..v3` Execution ZK & Mandatory 5-Attack Adversarial Refusal Suite.

use std::collections::BTreeMap;

use dsig_binfield::{BinExt, BinZkProfile};
use panzk_zkvm::sem_vm::{SemHidingPolicy, SemOutcome};
use panzk_zkvm::sbpf_zk_exec::{
    LiftedSettlementLane, SBPF_FRAME_SIZE, SBPF_MAX_SEM_FUEL, SBPF_MM_HEAP_START, SBPF_MM_INPUT_START,
    SBPF_MM_RODATA_START, SBPF_MM_STACK_START, SbpfExecutionTrace, SbpfLayout, SbpfShardInput,
    SbpfSysCfg, SbpfVersion, SbpfZkError, adversarial, build_defi_amm_token2022_swap_workload,
    build_sharded_defi_wave, build_spl_token_transfer_checked_workload, compute_sbpf_prog_digest,
    execute_sbpf_shard_semvm, insn, pinned_sbpf_zk_exec_program, prove_lifted_settlement_batch_zk,
    prove_sbpf_merge_node_zk, prove_sbpf_shard_zk, prove_sbpf_wave_zk, sbpf_raw, trace_sbpf_shard,
    verify_lifted_settlement_batch_zk, verify_sbpf_shard_zk, verify_sbpf_wave_zk,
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
        layout: SbpfLayout::for_version(SbpfVersion::V2, 16),
        sys: SbpfSysCfg::default(),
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

    // A fuel limit under which the unit counter could wrap is refused before the proof is read.
    let mut long = honest_proof.clone();
    long.statement.fuel_limit = SBPF_MAX_SEM_FUEL;
    assert!(matches!(
        verify_sbpf_shard_zk(&long.public_io, &long, BinZkProfile::Everyday80),
        Err(SbpfZkError::PublicIoMismatch(m)) if m.contains("fuel limit")
    ));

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
    // (a) Flip 1 bit in a call link (one instruction's call of the next one's region) -> REFUSED!
    // (b) Unsigned SPL Token transfer (`signer_flag = 0`): taken `JNE` branch returns error `r0 = 1`;
    //     attempting to claim `exit_code = 0` or redirect `PC` past the signer branch -> REFUSED!
    // =============================================================================================
    for link in 0..honest_proof.zk_proof.exec_links.len() {
        let mut bad_pc_link = honest_proof.clone();
        bad_pc_link.zk_proof.exec_links[link].tamper_for_test(|inner, _, _, _| inner.rv += BinExt::ONE);
        assert!(
            verify_sbpf_shard_zk(&bad_pc_link.public_io, &bad_pc_link, BinZkProfile::Everyday80).is_err(),
            "Attack 2a (forged call link {link}, which carries the next slot and the registers) MUST be refused!"
        );
    }
    let mut bad_chain = honest_proof.clone();
    bad_chain
        .zk_proof
        .adjacent
        .as_mut()
        .expect("the decode, opcode-table and hash chains are adjacent")
        .tamper_for_test(|inner, _, _, _| inner.groups[0].shift_vals[0] += BinExt::ONE);
    assert!(
        verify_sbpf_shard_zk(&bad_chain.public_io, &bad_chain, BinZkProfile::Everyday80).is_err(),
        "Attack 2a' (forged step of the decode chain) MUST be refused!"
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
    // ATTACK 6: a lie in the decoded table (the region number, an operand index or the successor of
    // the entry slot). The decode region compares every cell with its code word -> never `Ok`!
    // =============================================================================================
    let forged = adversarial::run_forged_decoded_slots(&honest_inp).expect("honest arena builds");
    assert_eq!(forged.len(), 14);
    for (bit, got) in forged {
        assert!(!matches!(got, Ok(SemOutcome::Ok)), "Attack 6 (bit {bit} of a decoded slot) MUST be refused: {got:?}");
    }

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

const VERSIONS: [SbpfVersion; 4] =
    [SbpfVersion::V0, SbpfVersion::V1, SbpfVersion::V2, SbpfVersion::V3];

/// A program with no input and no read-only data, `r10` at the end of the first stack frame.
fn program(version: SbpfVersion, code_slots: Vec<u64>) -> SbpfShardInput {
    let mut initial_regs = [0u64; 10];
    initial_regs[9] = SBPF_MM_STACK_START + SBPF_FRAME_SIZE;
    SbpfShardInput {
        shard_index: 0,
        version,
        code_slots,
        entry_pc: 0,
        rodata: Vec::new(),
        initial_regs,
        initial_ram: BTreeMap::new(),
        layout: SbpfLayout::for_version(version, 0),
        sys: SbpfSysCfg::default(),
        fuel_budget: 64,
    }
}

/// `reg = val` in two slots, in any version.
fn set64(version: SbpfVersion, reg: u8, val: u64) -> [u64; 2] {
    if version == SbpfVersion::V2 {
        [insn::mov32_imm(reg, val as i32), insn::hor64_imm(reg, (val >> 32) as u32)]
    } else {
        insn::lddw(reg, val)
    }
}

/// `r2 = addr; r0 = <access through r2>; exit`.
fn access(version: SbpfVersion, addr: u64, insn_word: u64) -> SbpfShardInput {
    let mut code = set64(version, 2, addr).to_vec();
    code.extend([insn_word, insn::exit()]);
    program(version, code)
}

/// The exit code the book reaches on `input`; the settled root it computes must be the specified one.
fn exit_code(input: &SbpfShardInput) -> u64 {
    execute_sbpf_shard_semvm(input, [1, 2, 3, 4]).expect("the book runs the program").0.exit_code
}

fn prove_and_verify(input: &SbpfShardInput) -> SbpfExecutionTrace {
    let (proof, trace, _) =
        prove_sbpf_shard_zk(input, BinZkProfile::Everyday80, [0x71; 32]).expect("prove");
    verify_sbpf_shard_zk(&proof.public_io, &proof, BinZkProfile::Everyday80).expect("verify");
    trace
}

fn assert_refused(input: &SbpfShardInput) {
    let got = trace_sbpf_shard(input).map(|t| t.exit_code);
    assert!(matches!(got, Err(SbpfZkError::ExecutionFault(_))), "{got:?}");
}

/// The outcome of the book on `input` with a witness made under `traced`.
fn book_outcome(input: &SbpfShardInput, traced: SbpfLayout) -> SemOutcome {
    let arena = adversarial::arena_traced_under(input, traced).expect("traces under the other layout");
    adversarial::run_arena(arena).expect("the book halts")
}

#[test]
fn alu32_results_extend_by_version() {
    let (max, neg) = (i32::MAX, i32::MIN);
    for ver in VERSIONS {
        let is_v2 = ver == SbpfVersion::V2;
        let ext = |r: u32| if is_v2 { r as u64 } else { r as i32 as i64 as u64 };
        let mul32_reg = sbpf_raw(if is_v2 { 0x8e } else { 0x2c }, 0, 2, 0, 0);
        for (a, b, op, want) in [
            (max, 1, insn::add32_reg(0, 2), ext(0x8000_0000)),
            (0, 1, insn::sub32_reg(0, 2), ext(0xFFFF_FFFF)),
            (0x4000_0000, 2, mul32_reg, ext(0x8000_0000)),
            (0, neg, insn::mov32_reg(0, 2), if is_v2 { 0xFFFF_FFFF_8000_0000 } else { 0x8000_0000 }),
            (0, neg, insn::mov32_imm(0, neg), 0x8000_0000),
        ] {
            let code = vec![insn::mov32_imm(0, a), insn::mov32_imm(2, b), op, insn::exit()];
            assert_eq!(exit_code(&program(ver, code)), want, "{ver:?} {op:#x}");
        }
    }
    // The four cases the two extensions differ in, proved.
    for (ver, op, b, want) in [
        (SbpfVersion::V3, insn::add32_reg(0, 2), 1, 0xFFFF_FFFF_8000_0000u64),
        (SbpfVersion::V2, insn::add32_reg(0, 2), 1, 0x8000_0000),
        (SbpfVersion::V3, insn::mov32_reg(0, 2), neg, 0x8000_0000),
        (SbpfVersion::V2, insn::mov32_reg(0, 2), neg, 0xFFFF_FFFF_8000_0000),
    ] {
        let code = vec![insn::mov32_imm(0, max), insn::mov32_imm(2, b), op, insn::exit()];
        assert_eq!(prove_and_verify(&program(ver, code)).exit_code, want, "{ver:?} {op:#x}");
    }
}

#[test]
fn callx_takes_an_address_and_calls_move_the_frame_by_layout() {
    // Slot 5 is the callee: it returns its own frame pointer. Slot 4 is the wrong landing place.
    let calls = |ver: SbpfVersion, addr: u64| {
        let mut code = set64(ver, 2, addr).to_vec();
        code.extend([insn::callx(ver, 2), insn::exit(), insn::exit()]);
        code.extend([insn::mov64_reg(0, 10), insn::exit()]);
        program(ver, code)
    };
    let text = SBPF_MM_RODATA_START;
    let r10 = SBPF_MM_STACK_START + SBPF_FRAME_SIZE;
    for ver in VERSIONS {
        for gaps in [false, true] {
            let mut inp = calls(ver, text + 8 * 5);
            inp.layout.gaps = gaps;
            let bump = match (ver, gaps) {
                (SbpfVersion::V1 | SbpfVersion::V2, _) => 0,
                (_, true) => 8192,
                (_, false) => 4096,
            };
            assert_eq!(exit_code(&inp), r10 + bump, "{ver:?} gaps={gaps}");
        }
    }
    assert_eq!(prove_and_verify(&calls(SbpfVersion::V3, text + 8 * 5)).exit_code, r10 + 4096);

    // Below the text and past its end; the book refuses both when the witness counts slots from
    // elsewhere.
    for addr in [text - 8, text + 8 * 7] {
        let inp = calls(SbpfVersion::V3, addr);
        assert_refused(&inp);
        let traced = SbpfLayout { text_vaddr: addr - 8 * 5, ..inp.layout };
        assert_eq!(book_outcome(&inp, traced), SemOutcome::Trap, "{addr:#x}");
    }
}

#[test]
fn accesses_past_the_end_of_a_region_are_refused() {
    let v3 = SbpfVersion::V3;
    let base = program(v3, vec![insn::exit()]).layout;
    let layout = SbpfLayout { input_len: 24, ..base };
    let longer = SbpfLayout {
        stack_len: layout.stack_len + 8,
        heap_len: layout.heap_len + 8,
        input_len: layout.input_len + 8,
        ..layout
    };
    for end in [
        SBPF_MM_STACK_START + layout.stack_len,
        SBPF_MM_HEAP_START + layout.heap_len,
        SBPF_MM_INPUT_START + layout.input_len,
    ] {
        let at = |word: u64| SbpfShardInput { layout, ..access(v3, end, word) };
        for last in [
            insn::ldxb(v3, 0, 2, -1),
            insn::stxb(v3, 2, 0, -1),
            insn::ldxdw(v3, 0, 2, -8),
            insn::stxdw(v3, 2, 0, -8),
        ] {
            assert_eq!(exit_code(&at(last)), 0);
            assert_eq!(book_outcome(&at(last), longer), SemOutcome::Ok, "{end:#x} {last:#x}");
        }
        for past in [
            insn::ldxb(v3, 0, 2, 0),
            insn::stxb(v3, 2, 0, 0),
            insn::ldxdw(v3, 0, 2, -7),
            insn::stxdw(v3, 2, 0, -7),
        ] {
            assert_refused(&at(past));
            assert_eq!(book_outcome(&at(past), longer), SemOutcome::Trap, "{end:#x} {past:#x}");
        }
    }
    let heap_end = SBPF_MM_HEAP_START + layout.heap_len;
    prove_and_verify(&access(v3, heap_end, insn::stxdw(v3, 2, 2, -8)));
}

#[test]
fn a_gapped_stack_maps_even_frames_only() {
    let v0 = SbpfVersion::V0;
    let at = |frame: u64, word: u64| {
        let mut inp = access(v0, SBPF_MM_STACK_START + frame * SBPF_FRAME_SIZE, word);
        inp.layout.gaps = true;
        inp.layout.stack_len = 4 * SBPF_FRAME_SIZE;
        inp
    };
    let flat = |inp: &SbpfShardInput| SbpfLayout {
        gaps: false,
        stack_len: 64 * SBPF_FRAME_SIZE,
        ..inp.layout
    };
    // The first and last mapped words: physical frames 0..4 are virtual frames 0, 2, 4, 6.
    for inp in [at(0, insn::stxdw(v0, 2, 2, 0)), at(7, insn::stxdw(v0, 2, 2, -8))] {
        assert_eq!(exit_code(&inp), 0);
        assert_eq!(book_outcome(&inp, flat(&inp)), SemOutcome::Ok);
    }
    for inp in [
        at(1, insn::ldxb(v0, 0, 2, 0)),    // an odd frame
        at(2, insn::ldxb(v0, 0, 2, -1)),   // its last byte
        at(1, insn::stxdw(v0, 2, 2, -4)),  // across a frame's end
        at(8, insn::ldxb(v0, 0, 2, 0)),    // past the last frame
    ] {
        assert_refused(&inp);
        assert_eq!(book_outcome(&inp, flat(&inp)), SemOutcome::Trap);
    }
    prove_and_verify(&at(2, insn::stxdw(v0, 2, 2, 0)));
}

#[test]
fn read_only_data_is_bound_to_the_program_digest() {
    let v3 = SbpfVersion::V3;
    let rodata: Vec<u8> = (0..21).map(|i| 0xA0 + i).collect();
    let load = |off: u64, word: u64| SbpfShardInput { rodata: rodata.clone(), ..access(v3, off, word) };

    let inp = load(20, insn::ldxb(v3, 0, 2, 0));
    let (proof, trace, _) =
        prove_sbpf_shard_zk(&inp, BinZkProfile::Everyday80, [0x72; 32]).expect("prove");
    verify_sbpf_shard_zk(&proof.public_io, &proof, BinZkProfile::Everyday80).expect("verify");
    assert_eq!(trace.exit_code, 0xB4);
    assert_eq!(exit_code(&load(5, insn::ldxdw(v3, 0, 2, 0))), 0xACAB_AAA9_A8A7_A6A5);
    assert_refused(&load(21, insn::ldxb(v3, 0, 2, 0)));
    assert_refused(&load(14, insn::ldxdw(v3, 0, 2, 0)));

    // A byte the program never reads still changes the digest, and the proof does not carry over.
    let mut other = inp.clone();
    other.rodata[3] ^= 1;
    let digest = |i: &SbpfShardInput| {
        compute_sbpf_prog_digest(i.version, &i.code_slots, i.entry_pc, &i.rodata, &i.layout)
    };
    assert_eq!(digest(&inp), proof.public_io.prog_digest);
    assert_ne!(digest(&inp), digest(&other));
    let mut swapped = proof.clone();
    swapped.public_io.prog_digest = digest(&other);
    assert!(
        verify_sbpf_shard_zk(&swapped.public_io, &swapped, BinZkProfile::Everyday80).is_err()
    );

    // Read-only cells anywhere but behind the code are outside the hash chain (`ro_base`, word 5).
    let honest = adversarial::arena_traced_under(&inp, inp.layout).expect("arena");
    assert_eq!(adversarial::run_arena(honest.clone()), Ok(SemOutcome::Ok));
    let mut moved = honest;
    let ro = 2 * moved[5] as usize;
    let copy = moved[ro..ro + 4].to_vec();
    moved[5] = moved.len() as u64 / 2;
    moved.extend(copy);
    assert_eq!(adversarial::run_arena(moved), Ok(SemOutcome::Trap));
}

/// Every opcode of every version, on operands at the edges of each family: the book's run ends with
/// the tracer's registers (folded into `r0`).
#[test]
fn every_opcode_agrees_with_the_tracer() {
    const EDGE: [u64; 7] = [0, 1, 7, 0x8000_0000, 0xFFFF_FFFF, 0x8000_0000_0000_0000, u64::MAX];
    let mut ran = 0usize;
    for ver in [SbpfVersion::V0, SbpfVersion::V1, SbpfVersion::V2, SbpfVersion::V3] {
        for opc in 0u8..=255 {
            // Calls and exits have tests of their own.
            if matches!(opc, 0x85 | 0x8d | 0x95) {
                continue;
            }
            for (k, &x) in EDGE.iter().enumerate() {
                let y = EDGE[(k * 3 + opc as usize) % 7];
                let imm = match opc {
                    0xd4 | 0xdc => [16, 32, 64][k % 3],
                    _ => [0i32, 1, -1, 31, 33, i32::MIN, 0x7FFF_FFFF][(k + opc as usize) % 7],
                };
                let mem = SBPF_MM_INPUT_START + 0x100 + k as u64;
                let is_mem = if ver == SbpfVersion::V2 {
                    matches!(opc, 0x2c | 0x3c | 0x8c | 0x9c | 0x27 | 0x37 | 0x87 | 0x97 | 0x2f | 0x3f | 0x8f | 0x9f)
                } else {
                    matches!(opc & 7, 1..=3)
                };
                let is_load = matches!(opc, 0x71 | 0x69 | 0x61 | 0x79 | 0x2c | 0x3c | 0x8c | 0x9c);
                let (r2, r3) = if !is_mem { (x, y) } else if is_load { (x, mem) } else { (mem, y) };
                let second = if opc == 0x18 { 0x1234_5678_0000_0000 } else { insn::mov64_imm(0, 5) };
                let mut inp = program(
                    ver,
                    vec![sbpf_raw(opc, 2, 3, if is_mem { -8 } else { 1 }, imm), second, insn::xor64_reg(0, 2), insn::exit()],
                );
                inp.initial_regs[1] = r2;
                inp.initial_regs[2] = r3;
                // The input ends inside the word at 0x100, after the bytes the widest access reaches.
                inp.layout.input_len = 0x106;
                inp.initial_ram.insert(SBPF_MM_INPUT_START + 0xF8, 0x0123_4567_89AB_CDEF);
                inp.initial_ram.insert(SBPF_MM_INPUT_START + 0x100, 0x0000_BA98_7654_3210);
                if trace_sbpf_shard(&inp).is_ok() {
                    execute_sbpf_shard_semvm(&inp, [1, 2, 3, 4])
                        .unwrap_or_else(|e| panic!("{ver:?} {opc:#x} x={x:#x} y={y:#x} imm={imm}: {e:?}"));
                    ran += 1;
                }
            }
        }
    }
    println!("{ran} instruction instances agree");
    assert!(ran > 2_000, "only {ran} instances ran");
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Runs proved over the part of a program they touch (`sbpf_zk_exec_sparse.sembook`, Lean `PanZk.Zkvm.SbpfSparse`): the same
//! runs as the whole book's, and tables of the arena in which every word is bound.
#![cfg(feature = "full")]

use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use panzk_zkvm::sbpf_zk_exec::{
    SBPF_MM_HEAP_START as HEAP, SBPF_MM_INPUT_START as INPUT, SBPF_MM_RODATA_START as RODATA, SBPF_MM_STACK_START as STACK, SbpfLayout,
    SbpfShardInput, SbpfSysCfg, SbpfVersion, SparseProgramImage, adversarial, build_defi_amm_token2022_swap_workload,
    build_spl_token_transfer_checked_workload, execute_sbpf_shard_semvm, execute_sparse_run, insn, pinned_sbpf_zk_exec_sparse_program,
    prove_sparse_run, syscall_number, verify_sparse_run,
};
use panzk_zkvm::sem_vm::SemOutcome;

const V: SbpfVersion = SbpfVersion::V0;

fn image(i: &SbpfShardInput) -> SparseProgramImage {
    SparseProgramImage::new(i.version, &i.code_slots, i.entry_pc, &i.rodata)
}

/// 300 slots and 1,000 bytes of read-only data. The run takes a division, a constant whose two slots lie in two leaves, a
/// call, a call by address, a branch each way, loads on both sides of a leaf's end in the read-only data, and a copy out of it.
fn everything() -> SbpfShardInput {
    let far = 200usize;
    let mut code = vec![insn::exit(); 300];
    let mut put = |at: usize, slots: &[u64]| code[at..at + slots.len()].copy_from_slice(slots);
    put(3, &[insn::mov64_imm(2, 1_000), insn::div64_imm(V, 2, 7), insn::jeq_imm(2, 5, 20), insn::ja(0)]);
    // Slots 7 and 8, of the first two leaves.
    put(7, &insn::lddw(3, RODATA + 126));
    put(9, &[insn::ldxw(V, 4, 3, 0), insn::jgt_imm(4, 0, 2), insn::mov64_imm(0, 9), insn::exit(), insn::call_rel((far - 14) as i32)]);
    put(14, &insn::lddw(5, RODATA + 8 * (far as u64 + 40)));
    put(16, &[insn::callx(V, 5)]);
    put(17, &insn::lddw(1, HEAP + 3));
    put(19, &insn::lddw(2, RODATA + 200));
    put(21, &[insn::mov64_imm(3, 21), insn::syscall(syscall_number::MEMCPY), insn::mov64_imm(0, 0), insn::exit()]);
    put(far, &[insn::add64_imm(4, 1), insn::exit()]);
    put(far + 40, &[insn::stxdw(V, 10, 4, -16), insn::exit()]);
    let mut initial_regs = [0; 10];
    initial_regs[0] = INPUT;
    initial_regs[9] = STACK + 0x1000;
    SbpfShardInput {
        shard_index: 0,
        version: V,
        code_slots: code,
        entry_pc: 3,
        rodata: (0..1_000u32).map(|i| (i * 7 + 3) as u8).collect(),
        initial_regs,
        initial_ram: BTreeMap::new(),
        layout: SbpfLayout::for_version(V, 64),
        sys: SbpfSysCfg::default(),
        fuel_budget: 100_000,
    }
}

#[test]
fn a_sparse_run_is_the_whole_books() {
    let mut cases = vec![everything()];
    for v in [SbpfVersion::V0, SbpfVersion::V1, SbpfVersion::V2, SbpfVersion::V3] {
        cases.push(build_spl_token_transfer_checked_workload(v, 0, INPUT, 500_000, 120_000, 75_000, 6));
        cases.push(build_defi_amm_token2022_swap_workload(v, 0, INPUT, 2, 1_000, 30, 1_000_000, 1));
    }
    for i in cases {
        let (whole, built, _) = execute_sbpf_shard_semvm(&i, [1; 4]).expect("the whole book runs");
        let (trace, io, exec) = execute_sparse_run(&i, &image(&i)).expect("the sparse book runs");
        assert_eq!((trace.post_ram, trace.pcs), (whole.post_ram, whole.pcs));
        assert_eq!((io.exit_code, io.cu_used, io.init_regs_digest), (whole.exit_code, whole.cu_used, built.public_io.init_regs_digest));
        assert_eq!(exec.statement.settled_root, io.settled_root());
        // The bound on the lanes is one.
        assert!(exec.statement.fuel_out > 0);
    }
}

/// Flip one bit of each word of the program's tables. A run on such an arena traps, or returns another root; but for the words
/// that say nothing: the second half of an opcode's cell, an empty entry and its cell's immediate, and the root's parent.
#[test]
fn every_word_of_the_tables_is_bound() {
    let input = everything();
    let image = image(&input);
    let (honest, io, _) = execute_sparse_run(&input, &image).expect("runs");
    assert!(honest.pcs.len() == 20 && honest.ro_loads.is_some());
    let (arena, fuel) = adversarial::sparse_arena(&input, &image).expect("the arena");
    let book = pinned_sbpf_zk_exec_sparse_program().unwrap();
    let accepts = |arena: Vec<u64>| {
        book.execute(0, 0, 0, fuel, [0; 4], arena)
            .is_ok_and(|e| e.statement.outcome == SemOutcome::Ok && e.statement.settled_root == io.settled_root())
    };
    assert!(accepts(arena.clone()));
    let at = |i: usize| 2 * arena[i] as usize;
    let (tab, dec, pcs, m, heads, rows, pays) = (at(25), at(21), at(46), arena[47] as usize, at(50), arena[51] as usize, at(4));
    let empty = |k: usize| arena[dec + 2 * k] == 62;
    let mut checked = 0;
    let mut try_word = |w: usize, says_nothing: bool| {
        for bit in [0, 33] {
            let mut forged = arena.clone();
            forged[w] ^= 1 << bit;
            assert!(!accepts(forged) || says_nothing, "word {w}, bit {bit}");
            checked += 1;
        }
    };
    (0..256).for_each(|i| try_word(tab + 2 * i, false));
    for k in 0..m {
        try_word(dec + 2 * k, false);
        try_word(dec + 2 * k + 1, empty(k));
        try_word(pcs + 2 * k, empty(k));
        try_word(pcs + 2 * k + 1, empty(k));
    }
    for j in 0..rows {
        try_word(heads + 2 * j, false);
        try_word(heads + 2 * j + 1, j == 0);
    }
    (0..8 * rows).for_each(|w| try_word(pays + w, false));
    // The header: the program's shape, the window and the start.
    [2, 3, 6, 36, 37, 38, 47, 48, 51, 52, 53, 54, 55, 56, 57].into_iter().for_each(|w| try_word(w, false));
    println!("{checked} forged arenas, {m} entries, {rows} nodes");
}

/// Entries that are honest in themselves, used where they do not belong.
#[test]
fn an_entry_answers_for_its_own_slot_only() {
    let input = everything();
    let image = image(&input);
    let (arena, fuel) = adversarial::sparse_arena(&input, &image).expect("the arena");
    let run = |arena| pinned_sbpf_zk_exec_sparse_program().unwrap().execute(0, 0, 0, fuel, [0; 4], arena).map(|e| e.statement.outcome);
    assert_eq!(run(arena.clone()), Ok(SemOutcome::Ok));
    let (dec, pcs, m, tape) = (arena[21], 2 * arena[46] as usize, arena[47], 2 * arena[7] as usize);
    let slot = |k: u64| arena[pcs + 2 * k as usize];
    let real: Vec<u64> = (0..m).filter(|&k| arena[2 * (dec + k) as usize] != 62).collect();
    // Every successor sent to every other entry.
    for &k in &real {
        let cell = 2 * (dec + k) as usize;
        let to = arena[cell] >> 32;
        if !real.contains(&to.wrapping_sub(dec)) {
            continue;
        }
        for &r in real.iter().filter(|&&r| slot(r) != slot(to - dec)) {
            let mut forged = arena.clone();
            forged[cell] = arena[cell] & 0xFFFF_FFFF | (dec + r) << 32;
            assert_eq!(run(forged), Ok(SemOutcome::Trap), "the successor of slot {} at slot {}", slot(k), slot(r));
        }
    }
    // The call by address sent to every other entry.
    let step = execute_sparse_run(&input, &image).unwrap().0.pcs.iter().position(|&p| p == 16).expect("the call");
    let honest = arena[tape + 2 * step];
    assert_eq!(slot(honest), 240);
    for &r in real.iter().filter(|&&r| r != honest) {
        let mut forged = arena.clone();
        forged[tape + 2 * step] = r;
        assert_eq!(run(forged), Ok(SemOutcome::Trap), "the call at slot {}", slot(r));
    }
}

#[test]
fn a_proof_is_of_its_program() {
    let input = everything();
    let honest = image(&input);
    let (proof, _) = prove_sparse_run(&input, &honest, BinZkProfile::Everyday80, [7; 32]).expect("proves");
    let check = |io| verify_sparse_run(&io, &proof, BinZkProfile::Everyday80);
    check(proof.public_io.clone()).expect("verifies");
    assert!(verify_sparse_run(&proof.public_io, &proof, BinZkProfile::Standard128).is_err());
    // Another program: a slot, a byte, the entry or the length that the run never came near.
    let other = |f: &dyn Fn(&mut SbpfShardInput)| {
        let mut i = input.clone();
        f(&mut i);
        image(&i).digest(&i.layout)
    };
    for d in [
        other(&|i| i.code_slots[299] ^= 1 << 40),
        other(&|i| i.rodata[999] ^= 1),
        other(&|i| i.entry_pc = 4),
        other(&|i| i.code_slots.push(0)),
        other(&|i| i.rodata.push(0)),
        other(&|i| i.version = SbpfVersion::V1),
        other(&|i| i.layout.gaps = true),
        other(&|i| i.layout.text_vaddr += 8),
    ] {
        assert_ne!(d, proof.public_io.prog_digest);
        let mut lied = proof.clone();
        lied.public_io.prog_digest = d;
        assert!(verify_sparse_run(&lied.public_io, &lied, BinZkProfile::Everyday80).is_err());
    }
}

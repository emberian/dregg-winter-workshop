// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run with trusted solana-trjitt-batch / solana-trjitt-mapped-test outputs.
//! Measures both Hiding(Everyday80) and Transparent(Common128) modes, including
//! heterogeneous multi-value batches sharing a single K1 registration.
use dsig_slab::sbpf_cfg::SbpfCfgMode;
use dsig_slab::sbpf_cfg::trjitt_batch::{
    InvocationWitness, MODE_BATCH_HIDING, MODE_BATCH_TRANSPARENT, Registration,
    prove_trjitt_batch_with_mode, verify_trjitt_batch_with_mode,
};
use std::time::Instant;

fn measure_mode(mode_name: &str, mode: SbpfCfgMode, other: SbpfCfgMode, name: &str, runs: &[InvocationWitness]) {
    let keys = runs
        .iter()
        .map(InvocationWitness::registration)
        .collect::<Vec<_>>();
    let t = Instant::now();
    let (s, mut proof) = prove_trjitt_batch_with_mode(runs, mode).unwrap();
    let prove = t.elapsed();
    let t = Instant::now();
    verify_trjitt_batch_with_mode(&keys, &s, &proof, mode).unwrap();
    let verify = t.elapsed();
    // Cross-mode rejection check (hiding proof must not verify as transparent and vice versa).
    assert!(verify_trjitt_batch_with_mode(&keys, &s, &proof, other).is_err());
    println!(
        "trjitt[{mode_name}] {name} n={} words={} bytes={} prove_ms={:.3} verify_ms={:.3} per_invocation_ms={:.3}",
        runs.len(),
        proof.committed_words,
        proof.bytes.len(),
        prove.as_secs_f64() * 1000.,
        verify.as_secs_f64() * 1000.,
        prove.as_secs_f64() * 1000. / runs.len() as f64,
    );
    if runs.len() <= 4 {
        let mut wrong = s.clone();
        let changed = wrong.invocations[0]
            .accounts
            .iter_mut()
            .find(|a| a.after != a.before)
            .unwrap();
        assert!(changed.writable);
        changed.writable = false;
        // Keep the image self-consistent. The actual write must still be refused.
        changed.after.clone_from(&changed.before);
        assert!(verify_trjitt_batch_with_mode(&keys, &wrong, &proof, mode).is_err());
        // Mutating an output byte in the claimed post-state must be rejected.
        let mut wrong = s.clone();
        let changed = wrong.invocations[0]
            .accounts
            .iter_mut()
            .find(|a| a.after != a.before)
            .unwrap();
        let pos = changed
            .after
            .iter()
            .zip(&changed.before)
            .position(|(a, b)| a != b)
            .unwrap();
        changed.after[pos] ^= 1;
        assert!(verify_trjitt_batch_with_mode(&keys, &wrong, &proof, mode).is_err());
        if !s.invocations[0].calls.is_empty() {
            let mut wrong = s.clone();
            wrong.invocations[0].calls.remove(0);
            assert!(verify_trjitt_batch_with_mode(&keys, &wrong, &proof, mode).is_err());
        }
        let mut wrong = s.clone();
        wrong.invocations[0].initial_r2 ^= 1;
        assert!(verify_trjitt_batch_with_mode(&keys, &wrong, &proof, mode).is_err());
        let mut wrong = s.clone();
        wrong.invocations[0].cu_used ^= 1;
        assert!(verify_trjitt_batch_with_mode(&keys, &wrong, &proof, mode).is_err());
        if runs.len() > 1 {
            let mut wrong = s.clone();
            #[cfg(feature = "test-tamper")]
            dsig_slab::sbpf_cfg::trjitt_batch::check_twist_mutation_with_mode(runs, &s, mode)
                .unwrap();
            wrong.invocations.swap(0, 1);
            assert!(verify_trjitt_batch_with_mode(&keys, &wrong, &proof, mode).is_err());
        }
        *proof.bytes.last_mut().unwrap() ^= 1;
        assert!(verify_trjitt_batch_with_mode(&keys, &s, &proof, mode).is_err());
    }
}

fn measure(name: &str, runs: &[InvocationWitness]) {
    measure_mode(
        "hiding-e80",
        MODE_BATCH_HIDING,
        MODE_BATCH_TRANSPARENT,
        name,
        runs,
    );
    measure_mode(
        "transparent-c128",
        MODE_BATCH_TRANSPARENT,
        MODE_BATCH_HIDING,
        name,
        runs,
    );
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("--heterogeneous") {
        let paths = &args[1..];
        assert!(
            paths.len() >= 2,
            "usage: trjitt_batch --heterogeneous WIT0 WIT1 [WIT2 ...]"
        );
        let first_bytes = std::fs::read(&paths[0]).unwrap();
        // Register ONE K1 from the first invocation only.
        let key = Registration::from_compiler(&first_bytes).unwrap();
        let mut distinct = Vec::new();
        for path in paths {
            let bytes = std::fs::read(path).unwrap();
            // Every distinct invocation must satisfy the SINGLE registered K1 key!
            let run = key.witness(&bytes).unwrap();
            assert_eq!(run.statement().exit_code, 0);
            // Flip a byte in the embedded final account data / witness and confirm rejection.
            let mut bad = bytes.clone();
            let last = bad.len() - 1;
            bad[last] ^= 1;
            assert!(key.witness(&bad).is_err());
            distinct.push(run);
        }
        // Confirm all invocations actually carry distinct account before/after states.
        for i in 0..distinct.len() {
            for j in (i + 1)..distinct.len() {
                assert_ne!(
                    distinct[i].statement().accounts,
                    distinct[j].statement().accounts,
                    "heterogeneous batch must use distinct operand inputs ({i} vs {j})"
                );
            }
        }
        println!(
            "registered single K1 for {} distinct invocations (cu={} mapped={})",
            distinct.len(),
            distinct[0].statement().cu_used,
            distinct[0].statement().accounts.len(),
        );
        measure("hetero-dynamic", &distinct);
        let scaled: Vec<_> = (0..16).map(|i| distinct[i % distinct.len()].clone()).collect();
        measure("hetero-dynamic-16", &scaled);
        return;
    }
    assert!(
        matches!(args.len(), 2 | 4 | 8),
        "counter.wit checked.wit [close.wit tip.wit [dyn0.wit dyn1.wit dyn2.wit dyn3.wit]]"
    );
    let mut items = vec![];
    for (name, path) in ["counter", "checked"].into_iter().zip(&args) {
        let mut bytes = std::fs::read(path).unwrap();
        let key = Registration::from_compiler(&bytes).unwrap();
        let run = key.witness(&bytes).unwrap();
        let io = run.statement();
        let tail = io.accounts.last().unwrap();
        assert_eq!(io.exit_code, 0);
        assert_eq!(
            io.initial_r2,
            tail.va + (tail.before.len() - 32 - io.ix_data.len()) as u64
        );
        assert_eq!(io.ix_data[0], if name == "counter" { 7 } else { 12 });
        assert!(io.accounts.len() > 1);
        // W1 embeds K1. Change the opcode at the relocated ELF entry.
        let elf_len = u32::from_le_bytes(bytes[20..24].try_into().unwrap()) as usize;
        let entry = 24 + elf_len + 8;
        let pc = u64::from_le_bytes(bytes[entry..entry + 8].try_into().unwrap()) as usize;
        bytes[entry + 12 + pc * 8] ^= 1;
        assert!(key.witness(&bytes).is_err());
        println!(
            "registered {name} r2={:#x} mapped={} cu={} syscall_count={}",
            io.initial_r2,
            io.accounts.len(),
            io.cu_used,
            io.calls.len()
        );
        for n in [1, 16, 64] {
            measure(name, &vec![run.clone(); n]);
        }
        items.push(run);
    }
    assert_eq!(items.len(), 2);
    items.push(items[0].clone());
    measure("mixed", &items);
    if args.len() >= 4 {
        let mut calls = Vec::new();
        for path in [&args[2], &args[3]] {
            let w = std::fs::read(path).unwrap();
            let reg = Registration::from_compiler(&w).unwrap();
            let run = reg.witness(&w).unwrap();
            assert!(!run.statement().calls.is_empty());
            calls.push(run);
        }
        assert_eq!(calls[0].statement().ix_data, [9]);
        assert_eq!(calls[1].statement().ix_data, [3, 7]);
        assert!(
            calls[1]
                .statement()
                .calls
                .iter()
                .any(|c| matches!(c.key, 0xa22b9c85 | 0xd7449092) && c.result == 0)
        );
        measure("calls", &calls);
    }
    if args.len() == 8 {
        let first_bytes = std::fs::read(&args[4]).unwrap();
        let key = Registration::from_compiler(&first_bytes).unwrap();
        let mut distinct = Vec::new();
        for path in &args[4..8] {
            let bytes = std::fs::read(path).unwrap();
            let run = key.witness(&bytes).unwrap();
            assert_eq!(run.statement().exit_code, 0);
            distinct.push(run);
        }
        for i in 0..distinct.len() {
            for j in (i + 1)..distinct.len() {
                assert_ne!(
                    distinct[i].statement().accounts,
                    distinct[j].statement().accounts
                );
            }
        }
        println!(
            "registered single K1 for 4 distinct dynamic invocations (cu={} mapped={})",
            distinct[0].statement().cu_used,
            distinct[0].statement().accounts.len(),
        );
        measure("hetero-dynamic", &distinct);
        let scaled: Vec<_> = (0..16).map(|i| distinct[i % distinct.len()].clone()).collect();
        measure("hetero-dynamic-16", &scaled);
    }
}

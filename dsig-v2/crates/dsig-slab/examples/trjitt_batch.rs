// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run with two trusted solana-trjitt-batch outputs (counter and TransferChecked).
//! Each size is a fresh proof. Setup and witness generation are outside the timer.
use dsig_slab::sbpf_cfg::trjitt_batch::{
    InvocationWitness, Registration, prove_trjitt_batch, verify_trjitt_batch,
};
use std::time::Instant;

fn measure(name: &str, runs: &[InvocationWitness]) {
    let keys = runs
        .iter()
        .map(InvocationWitness::registration)
        .collect::<Vec<_>>();
    let t = Instant::now();
    let (s, mut proof) = prove_trjitt_batch(runs).unwrap();
    let prove = t.elapsed();
    let t = Instant::now();
    verify_trjitt_batch(&keys, &s, &proof).unwrap();
    let verify = t.elapsed();
    println!(
        "trjitt {name} n={} words={} bytes={} prove_ms={:.3} verify_ms={:.3} per_invocation_ms={:.3}",
        runs.len(),
        proof.committed_words,
        proof.bytes.len(),
        prove.as_secs_f64() * 1000.,
        verify.as_secs_f64() * 1000.,
        prove.as_secs_f64() * 1000. / runs.len() as f64,
    );
    if runs.len() <= 3 {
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
        assert!(verify_trjitt_batch(&keys, &wrong, &proof).is_err());
        if !s.invocations[0].calls.is_empty() {
            let mut wrong = s.clone();
            wrong.invocations[0].calls.remove(0);
            assert!(verify_trjitt_batch(&keys, &wrong, &proof).is_err());
        }
        let mut wrong = s.clone();
        wrong.invocations[0].initial_r2 ^= 1;
        assert!(verify_trjitt_batch(&keys, &wrong, &proof).is_err());
        let mut wrong = s.clone();
        wrong.invocations[0].cu_used ^= 1;
        assert!(verify_trjitt_batch(&keys, &wrong, &proof).is_err());
        if runs.len() > 1 {
            let mut wrong = s.clone();
            #[cfg(feature = "test-tamper")]
            dsig_slab::sbpf_cfg::trjitt_batch::check_twist_mutation(runs, &s).unwrap();
            wrong.invocations.swap(0, 1);
            assert!(verify_trjitt_batch(&keys, &wrong, &proof).is_err());
        }
        *proof.bytes.last_mut().unwrap() ^= 1;
        assert!(verify_trjitt_batch(&keys, &s, &proof).is_err());
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(
        matches!(args.len(), 2 | 4),
        "counter.wit checked.wit [close.wit tip.wit]"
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
    if let [_, _, close, tip] = args.as_slice() {
        let mut calls = Vec::new();
        for path in [close, tip] {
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
}

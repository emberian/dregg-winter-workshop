//! Run against the exact books produced by Emit.lean, with the consumer
//! inputs from capture.py. No VM, proof, or witness chooses the trusted pins.
use dsig_binfield::BinZkProfile;
use panzk_zkvm::sem_vm::{SemOutcome, SemVmProgram, SemVmStatement, SemVmZkProof, SemHidingPolicy, SemProveOptions};
use std::{fs, time::Instant};

type Root = [u64; 4];
const TIER: BinZkProfile = BinZkProfile::Everyday80;
const MODES: [&str; 4] = ["member", "bounds", "joint", "opened"];

struct Read {
    key: Root,
    slot: Root,
    context: Root,
    result: Root,
    stamp: u64,
    now: u64,
    age: u64,
}

impl Read {
    fn load(path: &str) -> Self {
        let input = fs::read(path).unwrap();
        assert_eq!(input.len(), 152);
        let w: Vec<_> = input
            .chunks_exact(8)
            .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
            .collect();
        Self {
            key: w[0..4].try_into().unwrap(),
            slot: w[4..8].try_into().unwrap(),
            context: w[8..12].try_into().unwrap(),
            result: w[12..16].try_into().unwrap(),
            stamp: w[16],
            now: w[17],
            age: w[18],
        }
    }

    fn statement(&self, mode: &str) -> SemVmStatement {
        let floor = self.now.saturating_sub(self.age);
        SemVmStatement {
            entry_region: 0,
            arg0: if mode == "member" || mode == "bounds" {
                floor
            } else {
                floor.max(1)
            },
            arg1: self.now,
            fuel_limit: 2,
            pre_root: self.context,
            ret0: 6, // Five input pairs, then the next even-aligned hash pointer.
            fuel_out: 0,
            outcome: SemOutcome::Ok,
            settled_root: self.result,
            args: Vec::new(),
            outs: Vec::new(),
        }
    }

    fn arena(&self, mode: &str) -> Vec<u64> {
        let mut w = if mode == "opened" {
            self.slot
        } else {
            self.key
        }
        .to_vec();
        w.extend(self.context);
        w.extend([self.stamp, 0]);
        w
    }
}

// At the genesis boundary the host must distinguish the public bounds of
// a range-only request from those of a joint membership and range request.
fn genesis_control(book: &SemVmProgram, read: &Read, mode: &str) {
    let mut test = Read {
        stamp: 0,
        now: 20,
        age: 30,
        ..*read
    };
    // Synthetic context for a different request, never a chain observation.
    test.context[0] ^= 1;
    let expected = test.statement(mode);
    let run = |floor| {
        book.execute(0, floor, 20, 2, test.context, test.arena(mode))
            .unwrap()
    };
    let approved = run(expected.arg0);
    assert_eq!(
        approved.statement.outcome == SemOutcome::Ok,
        mode == "bounds"
    );
    if mode == "joint" || mode == "opened" {
        let weak = run(0);
        assert_eq!(weak.statement.outcome, SemOutcome::Ok);
        let proof = book.prove(&weak, &SemProveOptions::new(SemHidingPolicy::new(TIER), [9; 32])).unwrap();
        book.verify(&weak.statement, &proof, &SemHidingPolicy::new(TIER)).unwrap();
        let mut strict = weak.statement;
        strict.arg0 = expected.arg0; // identical digest, change only the minimum
        assert_eq!(strict.arg0, 1);
        assert!(book.verify(&strict, &proof, &SemHidingPolicy::new(TIER)).is_err());
    }
}

fn main() {
    let checking = match std::env::args().nth(1).as_deref() {
        Some("prove") => false,
        Some("check") => true,
        _ => panic!("expected prove or check"),
    };
    let read = Read::load(if checking {
        "expected.bin"
    } else {
        "request.bin"
    });
    let mut total = 0;
    for mode in MODES {
        let bytes = fs::read(format!("{mode}.sembook")).unwrap();
        let book = SemVmProgram::from_lean_book_bytes(&bytes).unwrap();
        let expected = read.statement(mode);
        let path = format!("{mode}.proof");
        if checking {
            let wire = fs::read(&path).unwrap();
            let decoded = SemVmZkProof::from_bytes(&wire).unwrap();
            book.verify(&expected, &decoded, &SemHidingPolicy::new(TIER)).unwrap();
            let mut different = read.statement(mode);
            different.settled_root[0] ^= 1;
            assert!(book.verify(&different, &decoded, &SemHidingPolicy::new(TIER)).is_err());
            println!("{mode}: independent statement accepted, changed read rejected");
            continue;
        }
        let run = |heap| {
            book.execute(0, expected.arg0, expected.arg1, 2, read.context, heap)
                .unwrap()
        };
        let exec = run(read.arena(mode));
        assert_eq!(exec.statement, expected);
        let t = Instant::now();
        let proof = book.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(TIER), [7; 32])).unwrap();
        let prove = t.elapsed();
        let wire = proof.to_bytes();
        let start = Instant::now();
        let decoded = SemVmZkProof::from_bytes(&wire).unwrap();
        book.verify(&expected, &decoded, &SemHidingPolicy::new(TIER)).unwrap();
        let verify = start.elapsed();
        fs::write(path, &wire).unwrap();
        if matches!(mode, "member" | "bounds") {
            total += wire.len();
        }
        println!(
            "{mode} book={} proof={} opening={} prove={prove:?} verify={verify:?}",
            bytes.len(),
            wire.len(),
            proof.opening.byte_len()
        );
        let mut other = read.statement(mode);
        other.arg1 += 1;
        assert!(book.verify(&other, &decoded, &SemHidingPolicy::new(TIER)).is_err());

        if mode != "member" {
            for invalid in [0, expected.arg0 - 1, expected.arg1 + 1] {
                let mut heap = read.arena(mode);
                heap[8] = invalid;
                assert_ne!(run(heap).statement.outcome, SemOutcome::Ok);
            }
        }
        genesis_control(&book, &read, mode);
        if mode == "opened" {
            assert_ne!(read.key, read.slot);
            assert_ne!(
                run(read.arena("joint")).statement.settled_root,
                expected.settled_root
            );
        }
        // The first word changes the raw key or precomputed slot. The
        // fifth changes the claimed context while keeping pre_root fixed.
        // An in-window timestamp can still be the wrong one for the read.
        for i in [0, 4, 8] {
            let mut wrong = read.arena(mode);
            if i == 8 {
                wrong[i] -= 1;
            } else {
                wrong[i] ^= 1;
            }
            let unrelated = run(wrong);
            assert_eq!(unrelated.statement.pre_root, expected.pre_root);
            assert_eq!(unrelated.statement.outcome, SemOutcome::Ok);
            assert_ne!(unrelated.statement.settled_root, expected.settled_root);
            let valid = book.prove(&unrelated, &SemProveOptions::new(SemHidingPolicy::new(TIER), [8; 32])).unwrap();
            book.verify(&unrelated.statement, &valid, &SemHidingPolicy::new(TIER)).unwrap();
            assert!(book.verify(&expected, &valid, &SemHidingPolicy::new(TIER)).is_err());
        }
    }
    if !checking {
        println!("separate={total} bytes; changed query and unrelated-heap controls passed");
    }
}

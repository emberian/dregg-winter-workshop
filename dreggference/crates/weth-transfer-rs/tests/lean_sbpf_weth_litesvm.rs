//! The Lean-compiled `wethTransfer` and its Rust comparator, run in the Solana runtime.
//!
//! `wethTransfer` (Trjitt/Compile/WethTransfer.lean in emberian/trjitt) is a Lean definition
//! that trjitt's compiler (`compileToElf`, the `trjitt-compile` executable) writes as an sBPF v3
//! ELF. This test deploys that ELF and this crate's Rust program in LiteSVM with the mainnet
//! feature set (`LiteSVM::new`), through the upgradeable loader, and sends each the same
//! transactions: accounts [holder (signer), source balance (writable), destination balance
//! (writable)], instruction data `wad` as four little-endian 64-bit limbs. A balance account is
//! owned by the program and holds 64 bytes: a key, then a 256-bit balance in four little-endian
//! limbs. Per case it checks the account-level behaviour the Lean module states (and
//! `Trjitt/Compile/WethSpec.lean` proves of the definition), that the two programs return the
//! same result and leave identical account data, and records the compute units each consumed.
//!
//! The ELFs: `WETH_LEAN_SO` and `WETH_RS_SO`, else `artifacts/weth_transfer_lean.so` and
//! `artifacts/weth_transfer_rs.so` beside this crate's manifest. `trjitt-compile` writes the
//! `stepBound` of the ELF it wrote to `<elf>.stepbound` (a decimal number, or `none` for a program
//! with a loop); the test reads that file and checks the Lean program's compute units to be at
//! most the bound in every case, which is what `wethElf_runs` proves of trjitt's machine. Run with
//! `--nocapture` for the table.

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use std::path::PathBuf;

const PROGRAM: Address = Address::new_from_array([0xA5; 32]);
const SOURCE: Address = Address::new_from_array([0x22; 32]);
const DESTINATION: Address = Address::new_from_array([0x33; 32]);
const RECIPIENT_KEY: [u8; 32] = [0x44; 32];
const SOL: u64 = 1_000_000_000;
const MAX: u64 = u64::MAX;

/// A 256-bit number as four little-endian 64-bit limbs, least significant first.
type U256 = [u64; 4];

#[derive(Clone, Copy, PartialEq)]
enum Shape {
    /// The holder signs and pays; source and destination are distinct.
    Signed,
    /// The holder is passed as a non-signer; another account pays and signs.
    Unsigned,
    /// The key stored in the source account differs from the holder's in its last byte.
    ForeignSource,
    /// The source account is passed again as the destination.
    SameAccount,
}

enum Expect {
    /// Success, with these balances afterwards.
    Moved { source: U256, destination: U256 },
    /// `InstructionError::Custom(code)`, nothing changed.
    Code(u32),
}

struct Case {
    name: &'static str,
    shape: Shape,
    source: U256,
    destination: U256,
    wad: U256,
    expect: Expect,
}

fn cases() -> Vec<Case> {
    vec![
        Case {
            name: "transfer",
            shape: Shape::Signed,
            source: [1_000_000, 0, 0, 0],
            destination: [5, 0, 0, 0],
            wad: [300_000, 0, 0, 0],
            expect: Expect::Moved { source: [700_000, 0, 0, 0], destination: [300_005, 0, 0, 0] },
        },
        // 2^192 - 1 and (2^256 - 1) + 1: the borrow crosses three limbs, the carry all four and
        // wraps modulo 2^256.
        Case {
            name: "borrow 3 limbs, carry wraps",
            shape: Shape::Signed,
            source: [0, 0, 0, 1],
            destination: [MAX, MAX, MAX, MAX],
            wad: [1, 0, 0, 0],
            expect: Expect::Moved { source: [MAX, MAX, MAX, 0], destination: [0, 0, 0, 0] },
        },
        // 5·2^128 - (2^128 + 2^64 + 1) and (2^64 - 1)(1 + 2^128) + (2^128 + 2^64 + 1).
        Case {
            name: "wad in three limbs",
            shape: Shape::Signed,
            source: [0, 0, 5, 0],
            destination: [MAX, 0, MAX, 0],
            wad: [1, 1, 1, 0],
            expect: Expect::Moved { source: [MAX, MAX - 1, 3, 0], destination: [0, 2, 0, 1] },
        },
        Case {
            name: "whole balance",
            shape: Shape::Signed,
            source: [7, 8, 9, 10],
            destination: [0, 0, 0, 0],
            wad: [7, 8, 9, 10],
            expect: Expect::Moved { source: [0, 0, 0, 0], destination: [7, 8, 9, 10] },
        },
        Case {
            name: "short balance",
            shape: Shape::Signed,
            source: [299_999, 0, 0, 0],
            destination: [5, 0, 0, 0],
            wad: [300_000, 0, 0, 0],
            expect: Expect::Code(10),
        },
        Case {
            name: "short in the top limb",
            shape: Shape::Signed,
            source: [MAX, MAX, MAX, 0],
            destination: [5, 0, 0, 0],
            wad: [0, 0, 0, 1],
            expect: Expect::Code(10),
        },
        Case {
            name: "no signature",
            shape: Shape::Unsigned,
            source: [1_000_000, 0, 0, 0],
            destination: [5, 0, 0, 0],
            wad: [300_000, 0, 0, 0],
            expect: Expect::Code(2),
        },
        Case {
            name: "source key not the holder's",
            shape: Shape::ForeignSource,
            source: [1_000_000, 0, 0, 0],
            destination: [5, 0, 0, 0],
            wad: [300_000, 0, 0, 0],
            expect: Expect::Code(9),
        },
        Case {
            name: "source is destination",
            shape: Shape::SameAccount,
            source: [1_000_000, 0, 0, 0],
            destination: [5, 0, 0, 0],
            wad: [300_000, 0, 0, 0],
            expect: Expect::Code(6),
        },
    ]
}

fn limbs_bytes(v: U256) -> Vec<u8> {
    v.iter().flat_map(|l| l.to_le_bytes()).collect()
}

fn balance_data(key: [u8; 32], balance: U256) -> Vec<u8> {
    let mut d = key.to_vec();
    d.extend(limbs_bytes(balance));
    d
}

fn balance_account(key: [u8; 32], balance: U256) -> Account {
    Account { lamports: SOL, data: balance_data(key, balance), owner: PROGRAM, executable: false, rent_epoch: 0 }
}

struct Run {
    result: Result<(), TransactionError>,
    cu: u64,
    source_before: Account,
    destination_before: Account,
    source: Account,
    destination: Account,
    logs: Vec<String>,
}

fn run(elf: &[u8], label: &str, case: &Case) -> Run {
    let mut svm = LiteSVM::new();
    svm.add_program(PROGRAM, elf)
        .unwrap_or_else(|e| panic!("{label}: the runtime did not load the ELF: {e:?}"));
    let holder = Keypair::new_from_array([0x11; 32]);
    let payer = Keypair::new_from_array([0x12; 32]);
    svm.airdrop(&holder.pubkey(), SOL).unwrap();
    svm.airdrop(&payer.pubkey(), SOL).unwrap();

    let mut stored_key = holder.pubkey().to_bytes();
    if case.shape == Shape::ForeignSource {
        stored_key[31] ^= 1;
    }
    let source_before = balance_account(stored_key, case.source);
    let destination_before = balance_account(RECIPIENT_KEY, case.destination);
    svm.set_account(SOURCE, source_before.clone()).unwrap();
    svm.set_account(DESTINATION, destination_before.clone()).unwrap();

    let signed = case.shape != Shape::Unsigned;
    let destination = if case.shape == Shape::SameAccount { SOURCE } else { DESTINATION };
    let ix = Instruction {
        program_id: PROGRAM,
        accounts: vec![
            AccountMeta::new_readonly(holder.pubkey(), signed),
            AccountMeta::new(SOURCE, false),
            AccountMeta::new(destination, false),
        ],
        data: limbs_bytes(case.wad),
    };
    let tx = if signed {
        Transaction::new_signed_with_payer(&[ix], Some(&holder.pubkey()), &[&holder], svm.latest_blockhash())
    } else {
        Transaction::new_signed_with_payer(&[ix], Some(&payer.pubkey()), &[&payer], svm.latest_blockhash())
    };
    let (result, meta) = match svm.send_transaction(tx) {
        Ok(meta) => (Ok(()), meta),
        Err(failed) => (Err(failed.err), failed.meta),
    };
    Run {
        result,
        cu: meta.compute_units_consumed,
        source_before,
        destination_before,
        source: svm.get_account(&SOURCE).unwrap(),
        destination: svm.get_account(&DESTINATION).unwrap(),
        logs: meta.logs,
    }
}

fn check(case: &Case, label: &str, r: &Run) {
    let ctx = || format!("[{label}, {}] logs:\n{}", case.name, r.logs.join("\n"));
    for (acct, before) in [(&r.source, &r.source_before), (&r.destination, &r.destination_before)] {
        assert_eq!((acct.lamports, acct.owner, acct.data.len()), (before.lamports, before.owner, 64), "{}", ctx());
    }
    match case.expect {
        Expect::Moved { source, destination } => {
            assert_eq!(r.result, Ok(()), "{}", ctx());
            let mut src = r.source_before.data.clone();
            src[32..].copy_from_slice(&limbs_bytes(source));
            let mut dst = r.destination_before.data.clone();
            dst[32..].copy_from_slice(&limbs_bytes(destination));
            assert_eq!(r.source.data, src, "source account data {}", ctx());
            assert_eq!(r.destination.data, dst, "destination account data {}", ctx());
        }
        Expect::Code(code) => {
            assert_eq!(
                r.result,
                Err(TransactionError::InstructionError(0, InstructionError::Custom(code))),
                "{}",
                ctx()
            );
            assert_eq!(r.source.data, r.source_before.data, "source account data {}", ctx());
            assert_eq!(r.destination.data, r.destination_before.data, "destination account data {}", ctx());
        }
    }
}

fn elf(var: &str, file: &str) -> (PathBuf, Vec<u8>) {
    let path = std::env::var_os(var)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts").join(file));
    let bytes = std::fs::read(&path)
        .unwrap_or_else(|e| panic!("{var}: cannot read {}: {e}", path.display()));
    (path, bytes)
}

/// `e_flags` of an ELF64 header: the sBPF version for Solana programs.
fn e_flags(elf: &[u8]) -> u32 {
    u32::from_le_bytes(elf[48..52].try_into().unwrap())
}

#[test]
fn lean_compiled_weth_transfer_matches_rust_in_the_runtime() {
    let (lean_path, lean) = elf("WETH_LEAN_SO", "weth_transfer_lean.so");
    let (rs_path, rs) = elf("WETH_RS_SO", "weth_transfer_rs.so");
    let bound_path = PathBuf::from(format!("{}.stepbound", lean_path.display()));
    let bound_text = std::fs::read_to_string(&bound_path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", bound_path.display()));
    let bound: Option<u64> = match bound_text.trim() {
        "none" => None,
        s => Some(s.parse().unwrap_or_else(|e| panic!("{}: {s:?}: {e}", bound_path.display()))),
    };
    println!("lean: {} ({} bytes, e_flags {})", lean_path.display(), lean.len(), e_flags(&lean));
    println!("rust: {} ({} bytes, e_flags {})", rs_path.display(), rs.len(), e_flags(&rs));

    let mut rows = Vec::new();
    for case in cases() {
        let l = run(&lean, "lean", &case);
        let r = run(&rs, "rust", &case);
        check(&case, "lean", &l);
        check(&case, "rust", &r);
        assert_eq!(l.result, r.result, "[{}] results differ", case.name);
        assert_eq!(l.source.data, r.source.data, "[{}] source data differs", case.name);
        assert_eq!(l.destination.data, r.destination.data, "[{}] destination data differs", case.name);
        if let Some(b) = bound {
            assert!(l.cu <= b, "[{}] Lean program used {} compute units, above its stepBound {b}", case.name, l.cu);
        }
        let result = match &l.result {
            Ok(()) => "ok".to_string(),
            Err(TransactionError::InstructionError(_, InstructionError::Custom(c))) => format!("code {c}"),
            Err(e) => format!("{e:?}"),
        };
        rows.push((case.name, result, l.cu, r.cu));
    }

    println!("{:<30} {:<8} {:>9} {:>9}", "case", "result", "lean CU", "rust CU");
    for (name, result, lcu, rcu) in &rows {
        println!("{name:<30} {result:<8} {lcu:>9} {rcu:>9}");
    }
    match bound {
        Some(b) => println!("Lean stepBound {b}: every case at or under it"),
        None => println!("{}: no stepBound (the program has a loop)", bound_path.display()),
    }
}

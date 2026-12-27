// SPDX-License-Identifier: AGPL-3.0-or-later

use panzk_ledger::sem_vm::{SemOutcome, SemVmProgram};
use panzk_ledger::solana_squared::step::{
    Batch, Ledger, Root, account,
    span::recursive::mosaic::kv::{Bundle, Guest, Intent, Program, Store, kv_sdk::ROW, timelock},
};

const FUEL: u64 = 1 << 32;
const MAX_PAIRS: usize = 3;
const INST: Root = [19; 4];
const ALICE: Root = [3; 4];
const BOB: Root = [7; 4];
const VAULT: Root = [8; 4];

fn batch(store: &Store, slot: u64) -> Batch {
    let mut ledger = Ledger::genesis(vec![(VAULT, account(&[1; 4], &store.root()))], &[]).unwrap();
    ledger.slot = slot;
    Batch::new(INST, &ledger)
}

#[test]
fn two_slot_split_preserves_tokens_and_refuses_foreign_slot() {
    let mut store = Store::default();
    store.put(ALICE, 2, [5, 20, 100, 77]).unwrap();
    store.put(BOB, 3, [0, 9, 100, 77]).unwrap();
    let split = |dst: u32| {
        let mut slots = vec![2, dst];
        slots.sort();
        Bundle::new(
            [7; 4],
            vec![Intent {
                caller: ALICE,
                account: VAULT,
                asset: 77,
                lamports: 0,
                amount: 0,
                argument: 2 | (u64::from(dst) << 32),
                slots,
            }],
        )
        .unwrap()
    };
    let b = batch(&store, 50);
    // Alice cannot open Bob's occupied slot 3 as the second row.
    assert!(split(3).prepare(0, &b, &store, timelock::split_move).is_err());
    // Alice can split half of slot 2 into her vacant slot 4 while Bob's slot 3 stays intact.
    let prep = split(4).prepare(0, &b, &store, timelock::split_move).unwrap();
    assert_eq!(prep.after().read(ALICE, 2).unwrap(), [5, 10, 100, 77]);
    assert_eq!(prep.after().read(ALICE, 4).unwrap(), [0, 10, 100, 77]);
    assert_eq!(prep.after().read(BOB, 3).unwrap(), [0, 9, 100, 77]);
    // Splitting into an existing position with an earlier unlock slot is refused.
    let mut shorter = store.clone();
    shorter.put(ALICE, 4, [0, 3, 90, 77]).unwrap();
    assert!(split(4).prepare(0, &batch(&shorter, 50), &shorter, timelock::split_move).is_err());
}

/// Real RV64IMC 2-slot execution against `--rvcfg-kv-leg ... 2 77`: verifies
/// adjacent overlapping slots `(2, 3)` update the rolling root cleanly, and
/// single-word arena tamper on the second row's root, siblings, or key is refused.
#[test]
#[ignore = "requires Lean emitters (rv-cfg-key, rv-cfg-wit, panzk-verifier-emit) and scripts/riscv-rustc"]
fn two_row_kv_book_checks_both_merkle_paths() {
    use std::{env, fs, path::PathBuf, process::Command};

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let emitter = env::var_os("SSQ_PROGRAM_EMITTER")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("panzk/lean/.lake/build/bin/panzk-verifier-emit"));
    let rv_cfg_key = env::var_os("SSQ_RV_CFG_KEY")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("rvlift/lean/.lake/build/bin/rv-cfg-key"));
    let rv_cfg_wit = env::var_os("SSQ_RV_CFG_WIT")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("rvlift/lean/.lake/build/bin/rv-cfg-wit"));
    let rustc_out = Command::new(repo.join("scripts/riscv-rustc")).output().expect("run scripts/riscv-rustc");
    assert!(rustc_out.status.success(), "scripts/riscv-rustc failed");
    let rustc = String::from_utf8(rustc_out.stdout).unwrap().trim().to_string();

    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let work = Cleanup(env::temp_dir().join(format!("ssq-kv-2row-{}-{nanos}", std::process::id())));
    fs::create_dir_all(&work.0).unwrap();
    let target_dir = work.0.join("target");
    let build = Command::new("cargo")
        .current_dir(repo.join("rvlift/guests"))
        .env("RUSTC", &rustc)
        .env("RUSTFLAGS", "-C target-feature=+c")
        .args([
            "build", "--locked", "-j4", "--release",
            "--target", "riscv64im-succinct-zkvm-elf",
            "--target-dir", target_dir.to_str().unwrap(),
            "--bin", "ssq_kv_vault2",
        ])
        .status()
        .unwrap();
    assert!(build.success(), "compiling ssq_kv_vault2 failed");

    let elf = target_dir.join("riscv64im-succinct-zkvm-elf/release/ssq_kv_vault2");
    let key_dir = work.0.join("vault2");
    fs::create_dir_all(&key_dir).unwrap();
    assert!(Command::new(&rv_cfg_key).arg(&elf).arg(&key_dir).status().unwrap().success());

    let semstate = work.0.join("vault2.semstate");
    let emit = Command::new(&emitter)
        .args(["--rvcfg-kv-leg"])
        .arg(key_dir.join("cfg.key"))
        .arg(key_dir.join("cfg.mosvk"))
        .args(["2", "77"])
        .arg(&semstate)
        .output()
        .unwrap();
    assert!(emit.status.success(), "emit 2-slot KV book failed: {}", String::from_utf8_lossy(&emit.stderr));

    let key = fs::read(key_dir.join("cfg.key")).unwrap();
    let mosvk = fs::read(key_dir.join("cfg.mosvk")).unwrap();
    let bytes = fs::read(&semstate).unwrap();
    let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap()));
    let program = Program::new(&key, &mosvk, 2, 77, book).unwrap();
    let guest = Guest { runner: &rv_cfg_wit, elf: &elf, key_dir: &key_dir };

    // Adjacent keys 2 and 3 share levels 1..31 in the depth-32 sparse tree.
    let mut store = Store::default();
    store.put(ALICE, 2, [5, 20, 100, 77]).unwrap();
    let bundle = Bundle::new(
        [29; 4],
        vec![Intent {
            caller: ALICE,
            account: VAULT,
            asset: 77,
            lamports: 0,
            amount: 0,
            argument: 2 | (3u64 << 32),
            slots: vec![2, 3],
        }],
    )
    .unwrap();
    let b = batch(&store, 50);
    let prep = bundle.prepare(0, &b, &store, timelock::split_move).unwrap();
    let wit = guest.record(prep, &work.0.join("trace")).unwrap();
    let exec = program.execute(&wit).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.statement.settled_root, wit.after().root());
    assert_eq!(wit.after().read(ALICE, 2).unwrap(), [5, 10, 100, 77]);
    assert_eq!(wit.after().read(ALICE, 3).unwrap(), [0, 10, 100, 77]);

    // Single-word arena tampers across both rows, specifically checking row 1's root,
    // first/shared/last sibling words, and key ordering.
    let arena = &exec.arena_words;
    let input = arena[7] as usize * 2;
    let output = arena[9] as usize * 2;
    let paths = arena[12] as usize * 2;
    let manifest = arena[13] as usize * 2;
    let row_stride = 66 * 2; // 2 cells next root + 64 cells (32 siblings) = 132 words per row
    let row1 = paths + row_stride;
    assert_eq!(&arena[row1..row1 + 4], &wit.after().root());
    assert_eq!(arena[input], 2);
    assert_eq!(arena[input + ROW], 3);
    assert_eq!(arena[output + ROW], 3);
    let arena = &arena[..manifest + 8 + 12 * MAX_PAIRS];
    let replay = |pre: Root, a: Vec<u64>| {
        book.execute_with_args(0, 0, 0, &program.terms(), FUEL, pre, a)
            .is_ok_and(|e| e.statement.outcome == SemOutcome::Ok)
    };
    assert!(replay(store.root(), arena.to_vec()));
    for j in [
        paths, paths + 4, paths + 4 * 32,
        row1, row1 + 4, row1 + 8, row1 + 4 * 32, row1 + 4 * 32 + 3,
        input + ROW, output + ROW,
    ] {
        let mut bad = arena.to_vec();
        bad[j] ^= 1;
        assert!(!replay(store.root(), bad), "tampered 2-row KV word {j} must be refused");
    }

    // Genuine RV64IMC trace over a forged second-row old value passes against `wrong.root()`
    // and MUST be refused when replayed against the real ledger root `store.root()`.
    let mut wrong = store.clone();
    wrong.put(ALICE, 3, [0, 4, 100, 77]).unwrap();
    let forged_prep = bundle.prepare(0, &batch(&wrong, 50), &wrong, timelock::split_move).unwrap();
    let forged = guest.record(forged_prep, &work.0.join("forged")).unwrap();
    let forged_exec = program.execute(&forged).unwrap();
    assert_eq!(forged_exec.statement.outcome, SemOutcome::Ok);
    let forged_manifest = forged_exec.arena_words[13] as usize * 2;
    let forged_arena = forged_exec.arena_words[..forged_manifest + 8 + 12 * MAX_PAIRS].to_vec();
    assert!(replay(wrong.root(), forged_arena.clone()));
    assert!(
        !replay(store.root(), forged_arena),
        "genuine RV64IMC trace over forged second-row old value must fail against the real root"
    );
}

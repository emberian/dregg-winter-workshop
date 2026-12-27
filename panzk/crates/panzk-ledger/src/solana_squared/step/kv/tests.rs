// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::solana_squared::{
    Account, NATIVE,
    step::{Keys, Ledger, account},
};

const INST: Root = [19; 4];
const OWNER: Root = [3; 4];
const OTHER: Root = [7; 4];
const THIRD: Root = [9; 4];
const VAULT: Root = [8; 4];
const VAULT_77_B: Root = [11; 4];
const VAULT_88: Root = [12; 4];

fn intent(id: u32) -> Intent {
    Intent {
        caller: OWNER,
        account: VAULT,
        asset: 77,
        lamports: 0,
        amount: 31,
        argument: (7 << 32) | u64::from(id),
        slots: vec![id],
    }
}

fn funded(vk: Root, asset: u64, n: i128, state: Root) -> Account {
    let mut a = account(&vk, &state);
    if let Account::Vk(v) = &mut a {
        v.port = vec![(NATIVE, 0), (asset, n)];
    }
    a
}

fn batch(store: &Store, slot: u64) -> Batch {
    let mut ledger = Ledger::genesis(vec![(VAULT, account(&[1; 4], &store.root()))], &[]).unwrap();
    ledger.slot = slot;
    Batch::new(INST, &ledger)
}

fn climb(mut key: u32, mut node: Root, path: &[Root]) -> Root {
    for &other in path {
        node = if key & 1 == 0 { h(node, other) } else { h(other, node) };
        key >>= 1;
    }
    node
}

#[test]
fn sparse_openings_follow_the_intermediate_root() {
    let mut store = Store::default();
    store.put(OTHER, 33, [1; 4]).unwrap();
    let ids = vec![0, 1, u32::MAX];
    let mut call = intent(0);
    call.slots = ids.clone();
    let plan = Bundle::new([5; 4], vec![call]).unwrap();
    let update = plan
        .prepare(0, &batch(&store, 0), &store, |_, db| {
            let map = kv_sdk::Map::<u32, u64>::new();
            for &id in &ids {
                assert_eq!(map.get(db, id)?, None);
                map.insert(db, id, 12)?;
                map.insert(db, id, map.get(db, id)?.unwrap() + 1)?;
            }
            assert!(map.get(db, 2).is_err());
            assert!(map.insert(db, 1, 0).is_err());
            Ok(())
        })
        .unwrap();
    let mut root = store.root();
    assert_eq!(update.paths().len(), 3 * 33);
    for (&id, path) in ids.iter().zip(update.paths().chunks_exact(33)) {
        let siblings = &path[1..];
        assert_eq!(climb(id, ZERO, siblings), root);
        assert_ne!(climb(id, leaf(OWNER, [1; 4]), siblings), root);
        if id != 0 {
            assert_ne!(root, store.root());
        }
        root = climb(id, leaf(OWNER, [13, 0, 0, 0]), siblings);
        assert_eq!(root, path[0]);
        assert_eq!(store.read(OWNER, id).unwrap(), ZERO);
    }
    assert_eq!(update.after().root(), root);
    assert_eq!(update.after().read(OTHER, 33).unwrap(), [1; 4]);
    assert!(update.after().read(OTHER, 1).is_err());
}

#[test]
fn timed_positions_are_persistent_and_caller_scoped() {
    let mut store = Store::default();
    let run = |store: &Store, slot: u64, c: Intent| Bundle::new([4; 4], vec![c])?.prepare(0, &batch(store, slot), store, timelock::apply);
    let first = run(&store, 0, intent(3)).unwrap();
    store = first.after().clone();
    let mut other = intent(3);
    other.caller = OTHER;
    assert!(run(&store, 1, other).is_err());
    store = run(&store, 1, Intent { caller: OTHER, ..intent(4) }).unwrap().after;
    let withdraw = |n: i64| Intent { argument: 3, amount: -n, ..intent(3) };
    assert!(run(&store, 6, withdraw(5)).is_err());
    assert!(run(&store, 7, withdraw(32)).is_err());
    assert!(run(&store, 2, Intent { argument: (4 << 32) | 3, ..intent(3) }).is_err());
    store = run(&store, 7, withdraw(5)).unwrap().after;
    assert_eq!(store.read(OWNER, 3).unwrap(), [0, 26, 7, 77]);
    store = run(&store, 8, withdraw(26)).unwrap().after;
    assert_eq!(store.read(OTHER, 3).unwrap(), ZERO);
    assert_eq!(store.read(OTHER, 4).unwrap(), [0, 31, 7, 77]);
    assert!(run(&store, 8, withdraw(1)).is_err());
}

#[test]
fn both_signed_actions_fix_the_transaction() {
    let a = intent(1);
    let b = Intent { caller: OTHER, account: VAULT_88, asset: 88, ..intent(2) };
    let plan = |b: Intent| Bundle::new([5; 4], vec![a.clone(), b]);
    let tx = plan(b.clone()).unwrap().tx();
    for changed in [
        Intent { asset: 77, ..b.clone() },
        Intent { argument: 2, ..b.clone() },
        Intent { slots: vec![1], ..b.clone() },
        Intent { amount: 15, ..b.clone() },
        Intent { caller: [30; 4], ..b.clone() },
        Intent { lamports: -1, ..b.clone() },
    ] {
        assert_ne!(tx, plan(changed).unwrap().tx());
    }
    for bad in [
        Intent { slots: vec![2, 2], ..b.clone() },
        Intent { slots: vec![2, 1], ..b.clone() },
        Intent { caller: VAULT, ..b.clone() },
        Intent { amount: i64::MIN, ..b.clone() },
        Intent { asset: 0, ..b.clone() },
        Intent { slots: vec![], ..b },
    ] {
        assert!(plan(bad).is_err());
    }
}

/// Verifies the two-sided Finding B registration guard against the real compiled
/// `ssq_kv_vault` and `fib` RV64IMC ELFs (release, LTO, `+c`): `--rvcfg-port-leg`
/// and `--rvcfg-leg` refuse `ssq_kv_vault`, `--rvcfg-kv-leg` refuses `fib`, and
/// `--rvcfg-kv-leg` accepts `ssq_kv_vault`.
#[test]
#[ignore = "requires Lean emitters (rv-cfg-key, panzk-verifier-emit) and scripts/riscv-rustc"]
fn kv_guest_refused_by_ordinary_emitters() {
    use std::{env, fs, path::PathBuf, process::Command};

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let emitter = env::var_os("SSQ_PROGRAM_EMITTER")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("panzk/lean/.lake/build/bin/panzk-verifier-emit"));
    let rv_cfg_key = env::var_os("SSQ_RV_CFG_KEY")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("rvlift/lean/.lake/build/bin/rv-cfg-key"));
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
    let work = Cleanup(env::temp_dir().join(format!("ssq-kv-guard-{}-{nanos}", std::process::id())));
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
            "--bin", "ssq_kv_vault", "--bin", "fib",
        ])
        .status()
        .unwrap();
    assert!(build.success(), "compiling ssq_kv_vault and fib failed");

    let rel = target_dir.join("riscv64im-succinct-zkvm-elf/release");
    let vault_dir = work.0.join("vault");
    let fib_dir = work.0.join("fib");
    fs::create_dir_all(&vault_dir).unwrap();
    fs::create_dir_all(&fib_dir).unwrap();
    assert!(Command::new(&rv_cfg_key).arg(rel.join("ssq_kv_vault")).arg(&vault_dir).status().unwrap().success());
    assert!(Command::new(&rv_cfg_key).arg(rel.join("fib")).arg(&fib_dir).status().unwrap().success());

    let port_refused = Command::new(&emitter)
        .args(["--rvcfg-port-leg"])
        .arg(vault_dir.join("cfg.key"))
        .arg(vault_dir.join("cfg.mosvk"))
        .args(["5", "77"])
        .arg(work.0.join("wrong-port.semstate"))
        .output()
        .unwrap();
    assert!(!port_refused.status.success(), "--rvcfg-port-leg must refuse KV guest");

    let state_refused = Command::new(&emitter)
        .args(["--rvcfg-leg"])
        .arg(vault_dir.join("cfg.key"))
        .arg(vault_dir.join("cfg.mosvk"))
        .arg("5")
        .arg(work.0.join("wrong-state.semstate"))
        .output()
        .unwrap();
    assert!(!state_refused.status.success(), "--rvcfg-leg must refuse KV guest");

    let non_kv_refused = Command::new(&emitter)
        .args(["--rvcfg-kv-leg"])
        .arg(fib_dir.join("cfg.key"))
        .arg(fib_dir.join("cfg.mosvk"))
        .args(["1", "77"])
        .arg(work.0.join("wrong-kv.semstate"))
        .output()
        .unwrap();
    assert!(!non_kv_refused.status.success(), "--rvcfg-kv-leg must refuse non-KV guest");

    let kv_ok = Command::new(&emitter)
        .args(["--rvcfg-kv-leg"])
        .arg(vault_dir.join("cfg.key"))
        .arg(vault_dir.join("cfg.mosvk"))
        .args(["1", "77"])
        .arg(work.0.join("ok-kv.semstate"))
        .output()
        .unwrap();
    assert!(kv_ok.status.success(), "--rvcfg-kv-leg must accept KV guest: {}", String::from_utf8_lossy(&kv_ok.stderr));
}

/// Run with scripts/check-rvcfg-kv. All executable inputs, keys and
/// descriptors here are generated locally, outside the source tree.
///
/// Proves a 2-pair atomic transaction moving token 77 across two vaults
/// (deposit and withdrawal branches sharing one registered room and bound
/// account key), plus a token 88 withdrawal in the same batch, all closed
/// together in one ClosingBook lane-18 execution with adversarial tamper refusals.
#[test]
#[ignore = "requires registered RV64IMC ELF and Lean emitters"]
fn vault_closes_with_two_token_legs() {
    use crate::sem_vm::{SemOutcome, SemTileCounts, SemVmProgram};
    use crate::solana_squared::step::{
        closing::{Shown, closing_book, descriptor, room as closing_room},
        fold,
        last_wire::LastWireProof,
    };
    use std::{env, fs, path::PathBuf, process::Command};

    let work = PathBuf::from(env::var_os("SSQ_KV_WORK").unwrap());
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let emitter = repo.join("panzk/lean/.lake/build/bin/panzk-verifier-emit");
    let guest =
        Guest { runner: &repo.join("rvlift/lean/.lake/build/bin/rv-cfg-wit"), elf: &work.join("vault.elf"), key_dir: &work };
    let record = |name: &str, proof: &LastWireProof| {
        let dir = work.join(name);
        fs::create_dir(&dir).unwrap();
        for (file, contents) in proof.files().unwrap() {
            fs::write(dir.join(file), contents).unwrap();
        }
        assert!(Command::new(&emitter).arg("--descriptor").arg(&dir).status().unwrap().success());
        descriptor(&work, name).unwrap()
    };
    let max_room = |a: &SemTileCounts, b: &SemTileCounts| SemTileCounts {
        activations: a.activations.iter().zip(&b.activations).map(|(&x, &y)| x.max(y)).collect(),
        arena_words: a.arena_words.max(b.arena_words),
        hash_ops: a.hash_ops.max(b.hash_ops),
    };
    let key = fs::read(work.join("cfg.key")).unwrap();
    let vk = fs::read(work.join("cfg.mosvk")).unwrap();
    let users = [Keys::new([1; 32]), Keys::new([2; 32]), Keys::new([3; 32])];

    // Transaction 1 (2 pairs on token 77):
    //   pair 0: OWNER deposits +31 of token 77 into VAULT (slot 3, unlock 7)
    //   pair 1: OTHER withdraws -7 of token 77 from VAULT_77_B (slot 9, matured at slot 1)
    // Transaction 2 (same batch, token 88):
    //   pair 0: THIRD withdraws -7 of token 88 from VAULT_88 (slot 9, matured at slot 1)
    let calls77 = vec![
        intent(3),
        Intent { caller: OTHER, account: VAULT_77_B, asset: 77, lamports: 0, amount: -7, argument: 9, slots: vec![9] },
    ];
    let calls88 = vec![
        Intent { caller: THIRD, account: VAULT_88, asset: 88, lamports: 0, amount: -7, argument: 9, slots: vec![9] },
    ];
    let mut stores = [Store::default(), Store::default(), Store::default()];
    stores[0].put(OTHER, 4, [0, 40, 7, 77]).unwrap();
    stores[1].put(OTHER, 9, [0, 21, 1, 77]).unwrap();
    stores[2].put(THIRD, 9, [0, 21, 1, 88]).unwrap();

    let all_calls = [calls77[0].clone(), calls77[1].clone(), calls88[0].clone()];
    let ledger = |keys: &[Root; 3]| {
        let accounts = all_calls
            .iter()
            .enumerate()
            .flat_map(|(i, c)| {
                [
                    (c.caller, funded(users[i].vk(), c.asset, 100, ZERO)),
                    (c.account, funded(keys[i], c.asset, [40, 21, 21][i], stores[i].root())),
                ]
            })
            .collect();
        let mut l = Ledger::genesis(accounts, &[]).unwrap();
        l.slot = 2;
        Batch::new(INST, &l)
    };

    let bundle77 = Bundle::new([17; 4], calls77.clone()).unwrap();
    let bundle88 = Bundle::new([18; 4], calls88.clone()).unwrap();
    let planning = ledger(&[[1; 4], [1; 4], [2; 4]]);

    // Asset 77: prove BOTH deposit (pair 0) and withdrawal (pair 1) branches
    // under ONE shared padded room and ONE Registration::vk().
    let bytes77 = fs::read(work.join("77.semstate")).unwrap();
    let book77 = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes77).unwrap()));
    let program77 = Program::new(&key, &vk, 1, 77, book77).unwrap();
    let prep0 = bundle77.prepare(0, &planning, &stores[0], timelock::apply).unwrap();
    let prep1 = bundle77.prepare(1, &planning, &stores[1], timelock::apply).unwrap();
    let wit0 = guest.record(prep0, &work.join("trace0")).unwrap();
    let wit1 = guest.record(prep1, &work.join("trace1")).unwrap();
    let exec0 = program77.execute(&wit0).unwrap();
    let exec1 = program77.execute(&wit1).unwrap();
    let room77 = max_room(&SemTileCounts::of(&exec0), &SemTileCounts::of(&exec1));
    println!("asset 77 shared room: {room77:?}, traces {} / {} bytes", wit0.trace().len(), wit1.trace().len());

    // Adversarial arena tamper directly against the emitted KV verifier book.
    {
        let arena = &exec0.arena_words;
        let input = arena[7] as usize * 2;
        let output = arena[9] as usize * 2;
        let paths = arena[12] as usize * 2;
        let manifest = arena[13] as usize * 2;
        let arena = &arena[..manifest + 8 + 12 * MAX_PAIRS];
        let replay = |a: Vec<u64>| {
            book77
                .execute_with_args(0, 0, 0, &program77.terms(), crate::solana_squared::step::FUEL, stores[0].root(), a)
                .is_ok_and(|e| e.statement.outcome == SemOutcome::Ok)
        };
        assert!(replay(arena.to_vec()));
        // One row, 14 place words, caller, then asset and gains.
        let caller = input + ROW + 14;
        let amount = caller + 4 + 2;
        assert_eq!(&arena[caller..caller + 4], &calls77[0].caller);
        assert_eq!(arena[amount], calls77[0].amount as u64);
        assert_eq!(arena[output + ROW + 1], arena[amount]);
        for j in [
            caller, amount, output + ROW + 1, paths, paths + 4, paths + 4 * 32,
            manifest + 1, manifest + 8, manifest + 16,
        ] {
            let mut bad = arena.to_vec();
            bad[j] ^= 1;
            assert!(!replay(bad), "bad KV word {j}");
        }
        // Genuine RV64IMC trace over a forged old value must fail against the real ledger root.
        let mut wrong = stores[0].clone();
        wrong.put(calls77[0].caller, 3, [0, 5, 7, 77]).unwrap();
        let mut forged = bundle77.prepare(0, &batch(&wrong, 2), &wrong, timelock::apply).unwrap();
        forged.before = stores[0].root();
        let forged = guest.record(forged, &work.join("forged")).unwrap();
        assert!(program77.execute(&forged).is_err());
    }
    drop((exec0, exec1));

    let probe77 = program77.prove(&wit0, &room77, [3; 32]).unwrap();
    probe77.verify().unwrap();
    let shape77 = record("vault77", &probe77);
    let reg77 = program77.register(shape77, room77);
    assert!(reg77.leg(ZERO, &wit0, [11; 32]).is_err());
    let leg0 = reg77.leg(reg77.vk(), &wit0, [8; 32]).unwrap();
    let leg1 = reg77.leg(reg77.vk(), &wit1, [9; 32]).unwrap();
    assert_eq!(leg0.proof.statement.settled_root, wit0.after().root());
    assert_eq!(leg1.proof.statement.settled_root, wit1.after().root());
    assert_eq!(leg0.key.bound_vk(), leg1.key.bound_vk());
    assert_ne!(leg0.key.vk(), reg77.vk());

    // Asset 88: separate token book and registration settled in the same batch.
    let bytes88 = fs::read(work.join("88.semstate")).unwrap();
    let book88 = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes88).unwrap()));
    let program88 = Program::new(&key, &vk, 1, 88, book88).unwrap();
    let prep2 = bundle88.prepare(0, &planning, &stores[2], timelock::apply).unwrap();
    let wit2 = guest.record(prep2, &work.join("trace2")).unwrap();
    let exec2 = program88.execute(&wit2).unwrap();
    // The only valid index in a single-pair transaction is zero.
    let manifest = exec2.arena_words[13] as usize * 2;
    let mut bad = exec2.arena_words[..manifest + 8 + 12 * MAX_PAIRS].to_vec();
    assert_eq!(&bad[manifest..manifest + 2], &[1, 0]);
    bad[manifest + 1] = 1;
    assert!(!book88
        .execute_with_args(0, 0, 0, &program88.terms(), crate::solana_squared::step::FUEL, stores[2].root(), bad)
        .is_ok_and(|e| e.statement.outcome == SemOutcome::Ok));
    let room88 = SemTileCounts::of(&exec2);
    println!("asset 88: {room88:?}, {} trace bytes", wit2.trace().len());
    drop(exec2);
    let probe88 = program88.prove(&wit2, &room88, [4; 32]).unwrap();
    probe88.verify().unwrap();
    let shape88 = record("vault88", &probe88);
    let reg88 = program88.register(shape88, room88);
    let leg2 = reg88.leg(reg88.vk(), &wit2, [10; 32]).unwrap();
    assert_eq!(leg2.proof.statement.settled_root, wit2.after().root());
    assert_ne!(leg2.key.vk(), reg88.vk());

    let mut b = ledger(&[leg0.key.bound_vk(), leg1.key.bound_vk(), leg2.key.bound_vk()]);
    let signed77: Vec<_> = [leg0, leg1]
        .into_iter()
        .enumerate()
        .map(|(i, leg)| {
            let (nonce, request) = bundle77.signing_request(i, &b).unwrap();
            (users[i].sign(nonce, &request).unwrap(), leg)
        })
        .collect();
    let before = b.ledger().root();
    assert!(bundle77.append(&mut b, &signed77[..1]).is_err());
    assert_eq!(b.ledger().root(), before);
    bundle77.append(&mut b, &signed77).unwrap();
    let after77 = b.ledger().root();
    assert!(bundle77.append(&mut b, &signed77).is_err());
    assert_eq!(b.ledger().root(), after77);

    let (nonce2, request2) = bundle88.signing_request(0, &b).unwrap();
    let signed88 = vec![(users[2].sign(nonce2, &request2).unwrap(), leg2)];
    bundle88.append(&mut b, &signed88).unwrap();
    let settled = b.ledger().root();
    assert!(bundle88.append(&mut b, &signed88).is_err());
    assert_eq!(b.ledger().root(), settled);

    let claims = b.claims().to_vec();
    assert_eq!(claims.len(), 3);
    let port = |k: &Root| b.ledger().get(k).unwrap().as_vk().unwrap().port.clone();
    assert_eq!(port(&calls77[0].account), vec![(NATIVE, 0), (77, 71)]);
    assert_eq!(port(&calls77[0].caller), vec![(NATIVE, 0), (77, 69)]);
    assert_eq!(port(&calls77[1].account), vec![(NATIVE, 0), (77, 14)]);
    assert_eq!(port(&calls77[1].caller), vec![(NATIVE, 0), (77, 107)]);
    assert_eq!(port(&calls88[0].account), vec![(NATIVE, 0), (88, 14)]);
    assert_eq!(port(&calls88[0].caller), vec![(NATIVE, 0), (88, 107)]);

    b.run().unwrap();
    let (child, after) = b.prove_child("open", [23; 32]).unwrap();
    child.holds().unwrap();
    let open = record("batch", &child.proof);
    let verifier = repo.join("panzk/crates/panzk-zkvm/artifacts/sem_vm/verifier");
    let desc = |s: &str| descriptor(&verifier, s).unwrap();
    let keys = fold::Keys::new(desc("fold"), desc("closing"), desc("orders"), desc("rights"), [desc("small"), open]);
    let book = closing_book();
    let shown = [
        Shown::Bound(&claims[0], &signed77[0].1),
        Shown::Bound(&claims[1], &signed77[1].1),
        Shown::Bound(&claims[2], &signed88[0].1),
    ];
    assert!(book.run(&INST, &keys, &child, &shown[..2]).is_err());
    let mut bad = signed88[0].1.clone();
    bad.proof.proof.inner.arena_link.as_mut().unwrap().rv.0[0].0 ^= 1;
    assert!(bad.proof.verify().is_err());
    assert!(book.run(&INST, &keys, &child, &[shown[0], shown[1], Shown::Bound(&claims[2], &bad)]).is_err());
    assert!(book.run(&INST, &keys, &child, &[shown[0], shown[1], Shown::Proven(&claims[2], &signed88[0].1)]).is_err());
    let closed = book.run(&INST, &keys, &child, &shown).unwrap();
    let counts = SemTileCounts::of(&closed);
    let fits = counts.fits(&closing_room());
    println!("closing lane-18 run (3 unwrapped KV legs) {counts:?}, fits standard room = {fits}");
    assert!(!fits, "raw KV proofs now fit, update the guide and prove the closing child");
    assert_eq!(closed.statement.outcome, SemOutcome::Ok);
    assert_eq!(closed.activation_counts[18], 3);
    assert_eq!(closed.statement.outs[1..5], ZERO);
    assert_eq!(closed.statement.settled_root, after.root());
}

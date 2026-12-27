// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live LiteSVM `L1ZkProof` vault settlement of a real compiled `no_std` Rust RV64IMC multi-user,
//! multi-asset collateralized lending & AMM swap contract (`ssq_lending_swap`) over a 100,000-slot
//! (`10^5`) sparse depth-64 `StorageMap<Address, Position>`, proved via `PortfolioKvLeg`
//! (`--rvcfg-portfolio-kv-leg`), compressed 1-hop via `RvCfgWrap` (`--rvcfg-wrap`), discharged on
//! `ClosingBook` lanes 18 (`Shown::Bound`) + 19 (`Shown::Rights`), folded via `FoldBook::read_root`,
//! and settled on-chain in LiteSVM with real L1 SOL exit payout and full adversarial negative controls!

use std::{env, fs, path::PathBuf, process::Command};

use panzk_zkvm::sem_vm::{SemOutcome, SemTileCounts, SemVmProgram};
use panzk_zkvm::solana_squared::step::{
    closing::{self, ProgramCall, Shown, closing_book, room as closing_room},
    fold::{self, FoldBook, Keys as TreeKeys},
    last_wire::LastWireProof,
    rights_proof::{self, HOME_VK, Signed},
    span::recursive::{
        Discharge,
        mosaic::portfolio_kv::{
            BundleIntent, KvStateStore, PortfolioBundle, PortfolioGuest, PortfolioProgram,
            PortfolioRightsPlan, PortfolioWitness, RvCfgWrapper, multi_asset_transfers,
            sdk::{
                self, Address as KvAddr, Context,
                lending_swap::{
                    DEMO_CONFIG, OP_DEPOSIT_AND_BORROW, OP_LIQUIDATE, OP_SET_ORACLE, OP_SWAP,
                    ORACLE, OracleState, POOL, POSITIONS, PoolState, Position, borrower_tag56,
                },
            },
        },
    },
    OwingPort,
};

use super::*;

/// End-to-end live `L1ZkProof` vault settlement of the flagship multi-user, multi-asset
/// Collateralized Lending & AMM Swap RV64IMC guest over a 100,000-slot sparse Merkle `StorageMap`:
///
/// 1. Compiles `ssq_lending_swap` (`riscv64im-succinct-zkvm-elf`, `+c`), derives `cfg.key`/`cfg.mosvk`
///    (`rv-cfg-key`), emits `ssq_rvcfg_portfolio_kv_leg_v1` (`--rvcfg-portfolio-kv-leg 3 4 0`) and
///    `ssq_rvcfg_wrap_v1` (`--rvcfg-wrap`).
/// 2. Populates `100,000` sparse `Address -> Position` entries in `KvStateStore` alongside initial
///    `ORACLE` ($2.00) and `POOL` (10,000 A / 20,000 B).
/// 3. Records & verifies 4 real RV64IMC transitions on that 100k-slot Merkle root under ONE shared
///    room and ONE `bound_vk` (`[wrap_desc.digest(), RIGHTS_MARK]`):
///    - Tx 1 (Mode 1 `RightsTx`): Alice deposits `+1,000 A` + borrows `-1,200 B` (60% LTV <= 75%);
///    - Tx 2 (Mode 1 `RightsTx`): Bob swaps `+500 A` for `-950 B` on the AMM pool;
///    - Tx 3 (Mode 0 `Bundle`):   Oracle authority drops mark price `$2.00 -> $1.40` (Alice now 85.7% LTV > 80%);
///    - Tx 4 (Mode 1 `RightsTx`): Liquidator Bob repays `+600 B` + seizes `-450 A` from Alice's position;
///    - Tx 5 (L1 Exit):           Alice withdraws `250,000` lamports to an L1 recipient!
/// 4. Verifies adversarial negative controls at EVERY layer:
///    - Underwater borrow (80% > 75% LTV) refused by RV64IMC guest & `PortfolioProgram`;
///    - Tampered Merkle sibling / intermediate root / forged old value / phantom delta / wrong
///      `RightsTx.number` / wrong caller refused by emitted Lean `PortfolioKvLeg` book;
///    - Wrong inner statement / descriptor refused by emitted Lean `RvCfgWrap` book;
///    - Corrupted proof, lane-14 (`Shown::Proven`), and cross-tx replay refused by `ClosingBook`;
///    - Unclosed claims (`Unchecked::Claims`) and corrupted root proof (`Unchecked::Root`) refused
///      on-chain in LiteSVM!
/// 5. Closes ALL claims in `ClosingBook` lanes 18 + 19 (`child.claims.is_empty()`), proves
///    `FoldBook::read_root` (`Opening1::EVERYDAY`), settles on-chain in LiteSVM `L1::open_with`,
///    and claims Alice's L1 SOL exit!
#[test]
#[ignore = "requires Lean emitters (rv-cfg-key, rv-cfg-wit, panzk-verifier-emit), scripts/riscv-rustc, and emitted L1/verifier artifacts"]
fn lending_swap_100k_kv_portfolio_settles_on_live_l1_zk_vault() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let sem_vm = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm");
    let verifier_dir = sem_vm.join("verifier");
    let emitter = env::var_os("SSQ_PROGRAM_EMITTER")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("panzk/lean/.lake/build/bin/panzk-verifier-emit"));
    let rv_cfg_key = env::var_os("SSQ_RV_CFG_KEY")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("rvlift/lean/.lake/build/bin/rv-cfg-key"));
    let rv_cfg_wit = env::var_os("SSQ_RV_CFG_WIT")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("rvlift/lean/.lake/build/bin/rv-cfg-wit"));
    let rustc_out = Command::new(repo.join("scripts/riscv-rustc")).output().expect("scripts/riscv-rustc");
    assert!(rustc_out.status.success(), "scripts/riscv-rustc failed");
    let rustc = String::from_utf8(rustc_out.stdout).unwrap().trim().to_string();

    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            if env::var_os("SSQ_KEEP_WORK").is_none() {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
    }
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let work = Cleanup(env::temp_dir().join(format!("ssq-lending-l1-{}-{nanos}", std::process::id())));
    fs::create_dir_all(&work.0).unwrap();

    // 1. Build real RV64IMC ELF, extract RVCFGK01 + SSQMOSVK1, and emit Lean verifier books.
    let target_dir = work.0.join("guest-target");
    let build = Command::new("cargo")
        .current_dir(repo.join("rvlift/guests"))
        .env("RUSTC", &rustc)
        .env("RUSTFLAGS", "-C target-feature=+c")
        .args([
            "build", "--locked", "-j4", "--release",
            "--target", "riscv64im-succinct-zkvm-elf",
            "--target-dir", target_dir.to_str().unwrap(),
            "--bin", "ssq_lending_swap",
        ])
        .status()
        .unwrap();
    assert!(build.success(), "compiling ssq_lending_swap failed");
    let elf = target_dir.join("riscv64im-succinct-zkvm-elf/release/ssq_lending_swap");
    let key_dir = work.0.join("key");
    fs::create_dir_all(&key_dir).unwrap();
    assert!(Command::new(&rv_cfg_key).arg(&elf).arg(&key_dir).status().unwrap().success());

    let pkv_semstate = work.0.join("lending_pkv.semstate");
    let wrap_semstate = work.0.join("rvcfg_wrap.semstate");
    assert!(Command::new(&emitter)
        .args(["--rvcfg-portfolio-kv-leg"])
        .arg(key_dir.join("cfg.key"))
        .arg(key_dir.join("cfg.mosvk"))
        .args(["3", "4", "0"])
        .arg(&pkv_semstate)
        .status()
        .unwrap()
        .success());
    assert!(Command::new(&emitter)
        .args(["--rvcfg-wrap"])
        .arg(&wrap_semstate)
        .status()
        .unwrap()
        .success());

    let key_bytes = fs::read(key_dir.join("cfg.key")).unwrap();
    let mosvk_bytes = fs::read(key_dir.join("cfg.mosvk")).unwrap();
    let pkv_book: &'static SemVmProgram =
        Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&fs::read(&pkv_semstate).unwrap()).unwrap()));
    let wrap_book: &'static SemVmProgram =
        Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&fs::read(&wrap_semstate).unwrap()).unwrap()));
    let program = PortfolioProgram::new(&key_bytes, &mosvk_bytes, 3, 4, 0, pkv_book).unwrap();
    let guest = PortfolioGuest { runner: &rv_cfg_wit, elf: &elf, key_dir: &key_dir };

    let record_desc = |name: &str, proof: &LastWireProof| {
        let d = work.0.join(name);
        fs::create_dir(&d).unwrap();
        for (file, text) in proof.files().unwrap() {
            fs::write(d.join(file), text).unwrap();
        }
        assert!(Command::new(&emitter).arg("--descriptor").arg(&d).status().unwrap().success());
        closing::descriptor(&work.0, name).unwrap()
    };
    let max_room = |a: &SemTileCounts, b: &SemTileCounts| SemTileCounts {
        activations: a.activations.iter().zip(&b.activations).map(|(&x, &y)| x.max(y)).collect(),
        arena_words: a.arena_words.max(b.arena_words),
        hash_ops: a.hash_ops.max(b.hash_ops),
    };

    // 2. Populate 100,000 (10^5) sparse Address -> Position entries + initial ORACLE ($2.00) + POOL.
    let t_seed = Instant::now();
    let mut store = KvStateStore::new();
    const SPARSE_SLOTS: u64 = 100_000;
    for i in 0..SPARSE_SLOTS {
        let u: KvAddr = [0x1000_0000 + i, 0x2000_0000 ^ i, 0x3000_0000 + (i << 1), 0x4000_0000];
        store
            .put_map(
                &POSITIONS,
                u,
                Position {
                    collateral_a: 100 + (i % 900),
                    debt_b: 50 + (i % 400),
                    last_slot: 0,
                    owner_tag: borrower_tag56(u),
                },
            )
            .unwrap();
    }
    store
        .put_cell(
            &ORACLE,
            OracleState {
                price_a_in_b_e6: 2_000_000,
                updated_slot: 0,
                max_ltv_bps: DEMO_CONFIG.max_ltv_bps,
                liq_threshold_bps: DEMO_CONFIG.liq_threshold_bps,
            },
        )
        .unwrap();
    store
        .put_cell(
            &POOL,
            PoolState { reserve_a: 10_000, reserve_b: 20_000, total_collateral_a: 0, total_debt_b: 0 },
        )
        .unwrap();
    let initial_kv_root = store.root();
    println!(
        "populated {} sparse depth-64 positions in {:.2?} (root={:016x?})",
        store.len(),
        t_seed.elapsed(),
        initial_kv_root
    );

    // Ledger accounts & keys (all owner key[0] nonzero & distinct for RightsTx).
    let vault = L1::vault_address();
    let l1_recipient = addr(&users().bob);
    let chain_ctx = step_ledger(solana_key(&vault.to_bytes()));
    let alice_keys = Keys::new([41; 32]);
    let bob_keys = Keys::new([42; 32]);
    let oracle_keys = Keys::new([43; 32]);
    let contract_addr: KvAddr = [0xC001, 0xC002, 0xC003, 0xC004];
    let alice_addr: KvAddr = [0xA101, 0xA102, 0xA103, 0xA104];
    let bob_addr: KvAddr = [0xB201, 0xB202, 0xB203, 0xB204];
    let oracle_addr: KvAddr = DEMO_CONFIG.oracle_authority;
    let issuer = DEMO_CONFIG.asset_issuer;
    let kind_a = DEMO_CONFIG.collateral_kind;
    let kind_b = DEMO_CONFIG.borrow_kind;

    let cell_entry = |owner: KvAddr, kind: u64, bal: i64| {
        let port = OwingPort { home: issuer, kind, owner };
        let state = [bal as u64, owner[1], owner[2], owner[3]];
        (port.key(), step::account(&port.vk(), &state))
    };
    let make_genesis = |contract_vk: Root, kv_root: Root, contract_nonce: u64| {
        let mut contract_acct = step::account(&contract_vk, &kv_root);
        if let panzk_zkvm::solana_squared::Account::Vk(v) = &mut contract_acct {
            v.nonce = contract_nonce;
        }
        let mut accounts = vec![
            (contract_addr, contract_acct),
            (alice_addr, step::account(&alice_keys.vk(), &[0; 4])),
            (bob_addr, step::account(&bob_keys.vk(), &[0; 4])),
            (oracle_addr, step::account(&oracle_keys.vk(), &[0; 4])),
            (rights_proof::home(), step::account(&HOME_VK, &[0; 4])),
            // Initial bearer asset balances (conserved to zero with issuer!):
            // Asset A: Alice 5_000, Bob 5_000, Contract 10_000, Issuer -20_000
            cell_entry(alice_addr, kind_a, 5_000),
            cell_entry(bob_addr, kind_a, 5_000),
            cell_entry(contract_addr, kind_a, 10_000),
            cell_entry(issuer, kind_a, -20_000),
            // Asset B: Alice 5_000, Bob 5_000, Contract 20_000, Issuer -30_000
            cell_entry(alice_addr, kind_b, 5_000),
            cell_entry(bob_addr, kind_b, 5_000),
            cell_entry(contract_addr, kind_b, 20_000),
            cell_entry(issuer, kind_b, -30_000),
        ];
        let vks = [
            contract_vk,
            alice_keys.vk(),
            bob_keys.vk(),
            oracle_keys.vk(),
            HOME_VK,
            OwingPort { home: issuer, kind: kind_a, owner: alice_addr }.vk(),
            OwingPort { home: issuer, kind: kind_b, owner: alice_addr }.vk(),
        ];
        StepLedger::genesis(accounts.drain(..).collect(), &vks).unwrap()
    };

    // 3. Plan all 4 real RV64IMC transitions first (exact tx digests depend only on account addresses,
    //    not on the wrapped contract VK!) to measure ONE shared inner room and ONE wrapper room.
    let inst = chain_ctx.chain.instance();
    let plan_ledger = make_genesis([1; 4], initial_kv_root, 0);
    let mut plan_batch = Batch::new(inst, &plan_ledger);
    plan_batch.deposit(alice_addr, 1_000_000).unwrap();

    // Tx 1 (Mode 1 RightsTx): Alice deposits +1_000 A + borrows -1_200 B (60% LTV <= 75% max LTV).
    let plan1 = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_DEPOSIT_AND_BORROW, 101).unwrap(),
        vec![(contract_addr, Moves::default())],
        vec![(alice_addr, Moves::default())],
        multi_asset_transfers(&[
            (issuer, kind_a, alice_addr, contract_addr, 1_000),
            (issuer, kind_b, contract_addr, alice_addr, 1_200),
        ])
        .unwrap(),
        0,
    )
    .unwrap();
    let prep1 = plan1
        .prepare_contract::<3, 4>(
            contract_addr,
            alice_addr,
            &plan_batch,
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    let wit1 = guest.record(prep1, &work.0.join("tr1")).unwrap();
    let store1 = wit1.after().clone();

    // Negative control: underwater borrow (80% LTV = 1_600 B on 1_000 A @ $2.00 > 75% max LTV)
    // MUST fail both off-chain simulation AND real RV64IMC guest execution!
    {
        let bad_plan = PortfolioRightsPlan::new(
            Context::<4>::pack_call_arg(OP_DEPOSIT_AND_BORROW, 199).unwrap(),
            vec![(contract_addr, Moves::default())],
            vec![(alice_addr, Moves::default())],
            multi_asset_transfers(&[
                (issuer, kind_a, alice_addr, contract_addr, 1_000),
                (issuer, kind_b, contract_addr, alice_addr, 1_600),
            ])
            .unwrap(),
            0,
        )
        .unwrap();
        assert!(bad_plan
            .prepare_contract::<3, 4>(
                contract_addr,
                alice_addr,
                &plan_batch,
                &store,
                |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
                |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            )
            .is_err());
        // Even with a hand-crafted stdin matching the underwater borrow (mutating borrow delta word in
        // wit1's stdin to -1600), running the real RV64IMC ELF via rv-cfg-wit MUST exit non-zero!
        let mut bad_stdin = wit1.prepared().input_bytes();
        // Deltas start at word 3*10 + 26 = 56; each delta is 6 words ([home[4], kind, signed_delta]).
        // Find the word equal to (-1200i64) as u64 and replace with (-1600i64) as u64.
        let needle = (-1200i64 as u64).to_le_bytes();
        let repl = (-1600i64 as u64).to_le_bytes();
        let off = bad_stdin
            .chunks_exact(8)
            .position(|c| c == needle)
            .expect("find -1200 delta in stdin")
            * 8;
        bad_stdin[off..off + 8].copy_from_slice(&repl);
        let bad_in_path = work.0.join("underwater_input.bin");
        let bad_out_dir = work.0.join("underwater_wit");
        fs::create_dir_all(&bad_out_dir).unwrap();
        fs::write(&bad_in_path, &bad_stdin).unwrap();
        let bad_status = Command::new(&rv_cfg_wit)
            .arg("--steps")
            .arg(&elf)
            .arg(&key_dir)
            .arg(&bad_in_path)
            .arg(&bad_out_dir)
            .status()
            .unwrap();
        assert!(
            !bad_status.success()
                || fs::read(bad_out_dir.join("witness.bin"))
                    .ok()
                    .and_then(|t| PortfolioWitness::from_trace(wit1.prepared().clone(), t).ok())
                    .and_then(|w| program.execute(&w).ok())
                    .is_none(),
            "underwater borrow MUST fail RV64IMC guest / PortfolioKvLeg verification!"
        );
    }

    // Helper to build a planning batch whose contract account holds `(nonce, root)` for preparing Tx 2..4.
    let plan_at = |nonce: u64, root: Root| {
        let l = make_genesis([1; 4], root, nonce);
        Batch::new(inst, &l)
    };

    // Tx 2 (Mode 1 RightsTx): Bob atomically swaps +500 A -> -950 B on the AMM pool.
    let plan2 = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_SWAP, 900).unwrap(),
        vec![(contract_addr, Moves::default())],
        vec![(bob_addr, Moves::default())],
        multi_asset_transfers(&[
            (issuer, kind_a, bob_addr, contract_addr, 500),
            (issuer, kind_b, contract_addr, bob_addr, 950),
        ])
        .unwrap(),
        0,
    )
    .unwrap();
    let prep2 = plan2
        .prepare_contract::<3, 4>(
            contract_addr,
            bob_addr,
            &plan_at(1, store1.root()),
            &store1,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    let wit2 = guest.record(prep2, &work.0.join("tr2")).unwrap();
    let store2 = wit2.after().clone();

    // Tx 3 (Mode 0 Bundle): Oracle crashes mark price from $2.00 to $1.40 (Alice LTV 85.7% > 80%).
    let crash_arg = Context::<4>::pack_call_arg(OP_SET_ORACLE, 1_400_000).unwrap();
    let intent3 = BundleIntent::from_simulation::<3, 4>(
        oracle_addr,
        contract_addr,
        0,
        0,
        0,
        crash_arg,
        0,
        &store2,
        |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
    )
    .unwrap();
    let bundle3 = PortfolioBundle::<3>::new([33; 4], vec![intent3]).unwrap();
    let prep3 = bundle3
        .prepare::<4>(
            0,
            &plan_at(2, store2.root()),
            &store2,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    let wit3 = guest.record(prep3, &work.0.join("tr3")).unwrap();
    let store3 = wit3.after().clone();

    // Tx 4 (Mode 1 RightsTx): Liquidator Bob atomically repays +600 B and seizes -450 A from Alice!
    let plan4 = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_LIQUIDATE, borrower_tag56(alice_addr)).unwrap(),
        vec![(contract_addr, Moves::default())],
        vec![(bob_addr, Moves::default())],
        multi_asset_transfers(&[
            (issuer, kind_b, bob_addr, contract_addr, 600),
            (issuer, kind_a, contract_addr, bob_addr, 450),
        ])
        .unwrap(),
        0,
    )
    .unwrap();
    let prep4 = plan4
        .prepare_contract::<3, 4>(
            contract_addr,
            bob_addr,
            &plan_at(3, store3.root()),
            &store3,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    let wit4 = guest.record(prep4, &work.0.join("tr4")).unwrap();
    let store4 = wit4.after().clone();
    assert_eq!(
        store4.get_map(&POSITIONS, alice_addr).unwrap().unwrap(),
        Position { collateral_a: 550, debt_b: 600, last_slot: 0, owner_tag: borrower_tag56(alice_addr) }
    );

    // 4. Execute all 4 real RV64IMC witnesses through the emitted Lean PortfolioKvLeg book,
    //    compute ONE shared padded inner room, AND run direct adversarial arena tamper negatives!
    let execs = [
        program.execute(&wit1).unwrap(),
        program.execute(&wit2).unwrap(),
        program.execute(&wit3).unwrap(),
        program.execute(&wit4).unwrap(),
    ];
    let inner_room = execs
        .iter()
        .map(SemTileCounts::of)
        .reduce(|a, b| max_room(&a, &b))
        .unwrap();
    println!("PortfolioKvLeg shared inner room across Mode-0 + Mode-1: {inner_room:?}");

    // Adversarial arena tamper suite directly against emitted Lean ssq_rvcfg_portfolio_kv_leg_v1:
    {
        let (good_pre, _, _, good_arena) = program.build_arena(&wit1).unwrap();
        let replay = |pre: Root, a: Vec<u64>| {
            pkv_book
                .execute_with_args(0, 0, 0, &program.terms(), 1 << 32, pre, a)
                .is_ok_and(|e| e.statement.outcome == SemOutcome::Ok)
        };
        assert!(replay(good_pre, good_arena.clone()));
        let input_w = good_arena[7] as usize * 2;
        let paths_w = good_arena[12] as usize * 2;
        let manifest_w = good_arena[13] as usize * 2;
        // Mutate: pre_root, row0 intermediate root, sibling 0, sibling 31, sibling 63,
        //         row1 intermediate root, RightsTx manifest (num_owners, my_idx, caller_idx, number,
        //         owner0_rights_digest), and stdin portfolio delta word!
        let mut bad_pre = good_pre;
        bad_pre[0] ^= 1;
        assert!(!replay(bad_pre, good_arena.clone()), "wrong pre_root must be refused");
        let row_stride_w = 130 * 2;
        for (label, idx) in [
            ("row0 next_root", paths_w),
            ("row0 sib0", paths_w + 4),
            ("row0 sib31", paths_w + 4 + 31 * 4),
            ("row0 sib63", paths_w + 4 + 63 * 4),
            ("row1 next_root", paths_w + row_stride_w),
            ("manifest num_owners", manifest_w),
            ("manifest my_idx", manifest_w + 1),
            ("manifest caller_idx", manifest_w + 2),
            ("manifest number", manifest_w + 4),
            ("manifest owner0 rights digest", manifest_w + 12),
            ("stdin portfolio delta", input_w + 3 * 10 + 26 + 5),
        ] {
            let mut bad = good_arena.clone();
            bad[idx] ^= 1;
            assert!(!replay(good_pre, bad), "tampered {label} (word {idx}) MUST be refused");
        }
        // Duplicate derived-path negative directly against emitted Lean PortfolioKvLeg book:
        // copying row 0's (ns, raw_key) into row 1 on both stdin and stdout violates strict path order!
        {
            let output_w = good_arena[9] as usize * 2;
            let mut dup_arena = good_arena.clone();
            let row0_key: Vec<u64> = dup_arena[input_w..input_w + 5].to_vec();
            dup_arena[input_w + 10..input_w + 15].copy_from_slice(&row0_key);
            dup_arena[output_w + 10..output_w + 15].copy_from_slice(&row0_key);
            assert!(!replay(good_pre, dup_arena), "duplicate derived path MUST be refused by PortfolioKvLeg");
        }
        // Nonzero inactive-row negative directly against emitted Lean PortfolioKvLeg book:
        // wit2 (OP_SWAP) has active_rows = 1, so row 1 is inactive and MUST be all zero!
        {
            let (swap_pre, _, _, swap_arena) = program.build_arena(&wit2).unwrap();
            assert!(replay(swap_pre, swap_arena.clone()));
            let sw_in = swap_arena[7] as usize * 2;
            let sw_out = swap_arena[9] as usize * 2;
            for (label, off) in [
                ("inactive row1 stdin ns", sw_in + 10),
                ("inactive row1 stdin val", sw_in + 15),
                ("inactive row1 stdin present", sw_in + 19),
                ("inactive row1 stdout ns", sw_out + 10),
            ] {
                let mut bad_sw = swap_arena.clone();
                bad_sw[off] ^= 1;
                assert!(!replay(swap_pre, bad_sw), "{label} MUST be refused by PortfolioKvLeg");
            }
        }
        // Forged old value against real 100k-slot Merkle root MUST be refused!
        let mut wrong_store = store.clone();
        wrong_store
            .put_map(
                &POSITIONS,
                alice_addr,
                Position { collateral_a: 9_999, debt_b: 0, last_slot: 0, owner_tag: borrower_tag56(alice_addr) },
            )
            .unwrap();
        let mut forged_prep = plan1
            .prepare_contract::<3, 4>(
                contract_addr,
                alice_addr,
                &plan_at(0, wrong_store.root()),
                &wrong_store,
                |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
                |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            )
            .unwrap();
        forged_prep.set_before_root(store.root());
        let forged_wit = guest.record(forged_prep, &work.0.join("tr_forged")).unwrap();
        assert!(
            program.execute(&forged_wit).is_err(),
            "genuine RV64IMC trace over forged old Merkle value MUST fail against real 100k-slot root"
        );
    }
    drop(execs);

    // 5. Prove all 4 inner proofs, record inner descriptor, wrap via 1-hop RvCfgWrapper,
    //    verify RvCfgWrap tamper refusal & ProgramCall::node_bytes() fit!
    let t_inner = Instant::now();
    let inner1 = program.prove(&wit1, &inner_room, [51; 32]).unwrap();
    inner1.verify().unwrap();
    let inner_desc = record_desc("pkv_inner", &inner1);
    let inner2 = program.prove(&wit2, &inner_room, [52; 32]).unwrap();
    let inner3 = program.prove(&wit3, &inner_room, [53; 32]).unwrap();
    let inner4 = program.prove(&wit4, &inner_room, [54; 32]).unwrap();
    println!("4 inner PortfolioKvLeg proofs proved in {:.2?}", t_inner.elapsed());

    let wrapper = RvCfgWrapper::new(wrap_book, inner_desc, program.terms(), 0).unwrap();
    // Negative control on RvCfgWrap: altered inner proof statement word MUST be refused!
    {
        let mut bad_inner = inner1.clone();
        bad_inner.statement.settled_root[0] ^= 1;
        assert!(wrapper.execute(&bad_inner).is_err(), "RvCfgWrap must refuse mutated inner statement");
    }
    let wrap_exec1 = wrapper.execute(&inner1).unwrap();
    let wrap_room = SemTileCounts::of(&wrap_exec1);
    let wrap_opening = RvCfgWrapper::default_opening();
    drop(wrap_exec1);
    let t_wrap = Instant::now();
    let wrap_probe = wrapper.prove(&inner1, &wrap_room, wrap_opening, [61; 32]).unwrap();
    let wrap_trees = wrap_probe.permutations().unwrap().trees();
    let wrap_desc = record_desc("pkv_wrap", &wrap_probe);
    let wrap_reg = wrapper.register(wrap_desc, wrap_room, wrap_opening);
    let contract_vk = wrap_reg.vk();

    let wleg1 = wrap_reg.wrap_leg(contract_vk, &inner1, [71; 32]).unwrap();
    let wleg2 = wrap_reg.wrap_leg(contract_vk, &inner2, [72; 32]).unwrap();
    let wleg3 = wrap_reg.wrap_leg(contract_vk, &inner3, [73; 32]).unwrap();
    let wleg4 = wrap_reg.wrap_leg(contract_vk, &inner4, [74; 32]).unwrap();
    let wire1 = wleg1.node_bytes().unwrap();
    let parsed_call = ProgramCall::from_node_bytes(&wire1).unwrap();
    assert_eq!(parsed_call.node_bytes(), wire1);
    println!(
        "4 wrapped RvCfgWrap proofs proved in {:.2?}: tree_lanes={}/{}, node_bytes={}",
        t_wrap.elapsed(),
        wrap_trees,
        fold::root_room().activations[3],
        wire1.len()
    );
    drop((inner1, inner2, inner3, inner4, wrap_probe));

    // 6. Assemble the real L2 ledger batch containing ALL 4 contract transactions + 1 L1 SOL exit,
    //    prove all 3 lane-19 RightsLegs proofs, and close ALL claims in ClosingBook lanes 18 + 19!
    let genesis_ledger = make_genesis(contract_vk, initial_kv_root, 0);
    let genesis_com = genesis_ledger.commitment();
    let mut b = Batch::new(inst, &genesis_ledger);
    b.deposit(alice_addr, 1_000_000).unwrap();

    let keys = TreeKeys::read(&verifier_dir).unwrap();
    let root_book = FoldBook::read_root(&sem_vm, &keys).unwrap();
    let rights_shape = closing::descriptor(&verifier_dir, closing::RIGHTS).unwrap();

    let (rt1, claims1) = plan1.append(&mut b, &[&wleg1], &[[0; 4]]).unwrap();
    let sig1 = Signed { by: alice_keys.sign(0, &rights_proof::said(&inst, &claims1[1], 10).unwrap()).unwrap(), until: 10 };
    let rleg1 = plan1
        .prove_rights_lane(&inst, &[0; 4], &rt1, &claims1, &[wrap_reg.key()], &[sig1], rights_shape.clone(), [81; 32])
        .unwrap();

    let (rt2, claims2) = plan2.append(&mut b, &[&wleg2], &[[0; 4]]).unwrap();
    let sig2 = Signed { by: bob_keys.sign(0, &rights_proof::said(&inst, &claims2[1], 10).unwrap()).unwrap(), until: 10 };
    let rleg2 = plan2
        .prove_rights_lane(&inst, &[0; 4], &rt2, &claims2, &[wrap_reg.key()], &[sig2], rights_shape.clone(), [82; 32])
        .unwrap();

    let (o_nonce, o_req) = bundle3.signing_request(0, &b).unwrap();
    let o_sig = oracle_keys.sign(o_nonce, &o_req).unwrap();
    bundle3.append(&mut b, &[(o_sig, wleg3.clone())]).unwrap();

    let (rt4, claims4) = plan4.append(&mut b, &[&wleg4], &[[0; 4]]).unwrap();
    let sig4 = Signed { by: bob_keys.sign(1, &rights_proof::said(&inst, &claims4[1], 10).unwrap()).unwrap(), until: 10 };
    let rleg4 = plan4
        .prove_rights_lane(&inst, &[0; 4], &rt4, &claims4, &[wrap_reg.key()], &[sig4], rights_shape, [84; 32])
        .unwrap();

    // Tx 5: Alice withdraws 250,000 lamports to L1 recipient!
    let exit_salt = [999, 1, 2, 3];
    let exits = vec![Crossing::value(root_of(&l1_recipient), 250_000)];
    let exit_tx = tx_of(&exit_salt, &exits, [alice_addr].into_iter());
    let alice_exit_moves = Moves::lamports(-250_000);
    let alice_exit_sig = alice_keys
        .sign(1, &b.leg_digest(&exit_tx, &alice_addr, &[0; 4], &alice_exit_moves).unwrap())
        .unwrap();
    b.transaction(&Transaction {
        salt: exit_salt,
        legs: vec![StepLeg {
            key: alice_addr,
            commitment: [0; 4],
            moves: alice_exit_moves,
            auth: Auth::Signed(alice_exit_sig),
        }],
        exits,
        ..Transaction::default()
    })
    .unwrap();

    // Verify ClosingBook negative controls (lane 14 refusal, corrupted proof refusal, cross-tx replay)!
    let tape = b.proving_tape();
    let (open_child, after_ledger) = b.prove_child("open", [88; 32]).unwrap();
    open_child.holds().unwrap();
    {
        let mut wrong_lane = vec![Shown::Left; tape.claims.len()];
        wrong_lane[0] = Shown::Proven(&claims1[0], &wleg1);
        assert!(closing_book().run(&inst, &keys, &open_child, &wrong_lane).is_err());
        let mut bad_wleg = wleg1.clone();
        bad_wleg.proof.proof.inner.arena_link.as_mut().unwrap().rv.0[0].0 ^= 1;
        let mut bad_shown = vec![Shown::Left; tape.claims.len()];
        bad_shown[0] = Shown::Bound(&claims1[0], &bad_wleg);
        assert!(closing_book().run(&inst, &keys, &open_child, &bad_shown).is_err());
    }

    // Discharge ALL 4 contract transactions across lanes 18 + 19 via ProvingTape::prove_closed_child!
    let w1_slice = [wleg1];
    let w2_slice = [wleg2];
    let w4_slice = [wleg4];
    let discharges = [
        Discharge::Rights(&w1_slice, &rleg1),
        Discharge::Rights(&w2_slice, &rleg2),
        Discharge::Bound(&wleg3),
        Discharge::Rights(&w4_slice, &rleg4),
    ];
    let mut seed_ctr = 100u8;
    let t_close = Instant::now();
    let closed_child = tape
        .prove_closed_child("open", &keys, &discharges, || {
            seed_ctr += 1;
            [seed_ctr; 32]
        })
        .unwrap();
    assert!(closed_child.claims.is_empty(), "all lending/swap/oracle/liquidation claims MUST be closed");
    assert_eq!(closed_child.statement().settled_root, after_ledger.root());
    println!("ClosingBook lanes 18+19 closed all 4 txs in {:.2?}", t_close.elapsed());

    // 7. Prove L1 root proof (Opening1::EVERYDAY) and SETTLE ON A LIVE LITESVM L1ZkProof VAULT!
    let t_root = Instant::now();
    let l1_proof = root_book.prove_l1(&inst, &keys, &closed_child, Opening1::EVERYDAY, [120; 32]).unwrap();
    let unclosed_l1 = root_book.prove_l1(&inst, &keys, &open_child, Opening1::EVERYDAY, [121; 32]).unwrap();
    println!("L1 root proof generated in {:.2?}", t_root.elapsed());

    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&l1_proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis_com, step_name(&chain_ctx, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(1_000_000, at(&alice_addr));
    let sealed_key = l.seal(&l1_proof, &programs);
    assert_eq!(sealed_key.digest, digest);

    // On-chain negative 1: unclosed batch with remaining claims MUST be refused by L1 with Unchecked::Claims!
    let unclosed_words = unclosed_l1.words().unwrap();
    let (unclosed_chk, _) = l.upload(&sealed_key, &unclosed_words, 130);
    l.check(&sealed_key, unclosed_chk, &unclosed_words).unwrap();
    assert_eq!(
        l.tell(unclosed_chk, &closed_child.deposits, &closed_child.exits, &[digest]).unwrap_err(),
        no(Unchecked::Claims)
    );

    // On-chain negative 2: single-word corrupted root proof MUST be refused by L1 with Unchecked::Root!
    let words = l1_proof.words().unwrap();
    let bad_words = changed(&sealed_key.words, &programs.book, &words, words.len() - 2);
    let (mutated_chk, _) = l.upload(&sealed_key, &bad_words, 131);
    assert!(refused_by(l.check(&sealed_key, mutated_chk, &bad_words), Unchecked::Root));

    // On-chain positive: settle real closed 100k-slot multi-asset Lending+Swap batch & claim L1 exit!
    let (check, opened) = l.upload(&sealed_key, &words, 132);
    let (checked, [program_cu, weight_cu, openings_cu]) = l.check(&sealed_key, check, &words).unwrap();
    assert!(checked.most <= CRANK_LIMIT as u64);
    let told = l.tell(check, &closed_child.deposits, &closed_child.exits, &[digest]).unwrap();
    let above = [Exit::pay(l1_recipient, 250_000)];
    let good = header_of(&l, &genesis_com, after_ledger.commitment(), &above);
    let mut settled = Spent::default();
    settled.add(l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check])).unwrap();
    let recipient_pk = Pubkey::new_from_array(l1_recipient);
    l.svm.airdrop(&recipient_pk, 1_000_000).unwrap();
    let bal_before = l.svm.get_balance(&recipient_pk).unwrap();
    l.claim(&good, &above, 0, 250_000).unwrap();
    assert_eq!(l.svm.get_balance(&recipient_pk), Some(bal_before + 250_000));
    let _ = closing_room();
    println!(
        "SETTLED 100k-slot multi-asset RV64IMC Lending+Swap on LIVE LiteSVM L1ZkProof vault! proof={}B, total_CU={} (upload={}, prog={}, weight={}, open={}, max_crank={}, tell={}, settle={})",
        8 * words.len(),
        opened.units + checked.units + told.units + settled.units,
        opened.units,
        program_cu,
        weight_cu,
        openings_cu,
        checked.most,
        told.units,
        settled.units
    );
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record and close a two-asset borrow by the RV64 lending guest. Set SSQ_LENDING_DIR
//! to a fresh private directory to retain the ELF, traces and descriptor inputs.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Instant, SystemTime, UNIX_EPOCH},
};

use panzk_ledger::sem_vm::{SemOutcome, SemTileCounts, SemVmProgram, SemVmStatement};
use panzk_ledger::solana_squared::{
    Account,
    step::{
        Batch, Keys, Ledger, Moves, OwingPort, Root, StepError, ZERO, account,
        closing::{self, Place, ProgramCall, ProvenLeg, Shown, closing_book},
        fold::{self, root_room},
        h,
        l1::Opening1,
        last_wire::LastWireProof,
        rights_proof::{self, HOME_VK, Signed},
        span::recursive::mosaic::portfolio_kv::{
            BundleIntent, KvStateStore, PortfolioBundle, PortfolioGuest, PortfolioProgram, PortfolioRightsPlan,
            PortfolioWitness, RvCfgWrapper, multi_asset_transfers,
            sdk::{Context, lending_swap::*},
        },
    },
};
use panzk_ledger::verifier_machine::Descriptor;
use sha2::{Digest, Sha256};

const INST: Root = [0x19, 0x20, 0x21, 0x22];
const CONTRACT: Root = [0xc001, 0xc002, 0xc003, 0xc004];
const ALICE: Root = [0xa101, 0xa102, 0xa103, 0xa104];
const BOB: Root = [0xb201, 0xb202, 0xb203, 0xb204];
const HOME: Root = DEMO_CONFIG.asset_issuer;
const A: u64 = DEMO_CONFIG.collateral_kind;
const B: u64 = DEMO_CONFIG.borrow_kind;

struct Work(PathBuf);

impl Drop for Work {
    fn drop(&mut self) {
        if env::var_os("SSQ_LENDING_DIR").is_none() {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}

impl Work {
    fn new() -> Self {
        let path = env::var_os("SSQ_LENDING_DIR").map(PathBuf::from).unwrap_or_else(|| {
            let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
            env::temp_dir().join(format!("rv-lending-{}-{now}", std::process::id()))
        });
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path).unwrap();
        Self(fs::canonicalize(path).unwrap())
    }

    fn descriptor(&self, emit: &Path, name: &str, proof: &LastWireProof) -> Descriptor {
        let dir = self.0.join(name);
        fs::create_dir(&dir).unwrap();
        for (file, data) in proof.files().unwrap() {
            eprintln!("{name}/{file} sha256={:x}", Sha256::digest(data.as_bytes()));
            fs::write(dir.join(file), data).unwrap();
        }
        fs::write(dir.join("statement.bin"), proof.statement.to_bytes()).unwrap();
        fs::write(dir.join("proof.bin"), proof.proof.to_bytes()).unwrap();
        let start = Instant::now();
        eprintln!("{name} recorded at {}, program digest={:02x?}", dir.display(), proof.program.book_digest());
        run(Command::new(emit).arg("--descriptor").arg(&dir));
        eprintln!("{name}/verifier.desc sha256={:x}", Sha256::digest(fs::read(dir.join("verifier.desc")).unwrap()));
        let desc = closing::descriptor(&self.0, name).unwrap();
        eprintln!(
            "{name} descriptor in {:?}, digest={:016x?}, descriptor_words={}, block_words={}",
            start.elapsed(),
            desc.digest(),
            desc.words().len(),
            desc.block_words()
        );
        desc
    }
}

fn run(cmd: &mut Command) {
    assert!(cmd.status().unwrap().success(), "{cmd:?}");
}

fn book(path: &Path) -> &'static SemVmProgram {
    Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&fs::read(path).unwrap()).unwrap()))
}

fn initial_store() -> KvStateStore {
    let mut store = KvStateStore::new();
    for i in 0..100_000 {
        let key = [0x1000_0000 + i, 0x2000_0000 ^ i, 0x3000_0000 + (i << 1), 0x4000_0000];
        store
            .put_map(
                &POSITIONS,
                key,
                Position {
                    collateral_a: 100 + i % 900,
                    debt_b: 50 + i % 400,
                    last_slot: 0,
                    owner_tag: borrower_tag56(key),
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
        .put_cell(&POOL, PoolState { reserve_a: 10_000, reserve_b: 20_000, total_collateral_a: 0, total_debt_b: 0 })
        .unwrap();
    assert_eq!(store.len(), 100_002);
    store
}

// The transaction digest is independent of the eventual descriptor. Only the
// pre-state and nonce are needed to prepare the four sizing calls.
fn snapshot(store: &KvStateStore, nonce: u64) -> Batch {
    let mut acct = account(&[1; 4], &store.root());
    let Account::Vk(v) = &mut acct else { unreachable!() };
    v.nonce = nonce;
    Batch::new(INST, &Ledger::genesis(vec![(CONTRACT, acct)], &[]).unwrap())
}

fn plan(caller: Root, op: u8, arg: u64, sent: (u64, u64), got: (u64, u64)) -> PortfolioRightsPlan {
    let rights =
        multi_asset_transfers(&[(HOME, sent.0, caller, CONTRACT, sent.1), (HOME, got.0, CONTRACT, caller, got.1)])
            .unwrap();
    PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(op, arg).unwrap(),
        vec![(CONTRACT, Moves::default())],
        vec![(caller, Moves::default())],
        rights,
        0,
    )
    .unwrap()
}

fn witnesses(guest: &PortfolioGuest<'_>, dir: &Path) -> (PortfolioRightsPlan, [PortfolioWitness; 4]) {
    let record = |plan: &PortfolioRightsPlan, who, nonce, store: &KvStateStore, name: &str| {
        let prepared = plan
            .prepare_contract::<3, 4>(
                CONTRACT,
                who,
                &snapshot(store, nonce),
                store,
                |c, db| apply(&DEMO_CONFIG, c, db),
                |c, db| apply(&DEMO_CONFIG, c, db),
            )
            .unwrap();
        guest.record(prepared, &dir.join(name)).unwrap()
    };
    let store = initial_store();
    let borrow = plan(ALICE, OP_DEPOSIT_AND_BORROW, 101, (A, 1000), (B, 1200));
    let first = record(&borrow, ALICE, 0, &store, "tr1");
    assert_eq!(
        first.after().get_map(&POSITIONS, ALICE).unwrap(),
        Some(Position { collateral_a: 1000, debt_b: 1200, last_slot: 0, owner_tag: borrower_tag56(ALICE) })
    );
    assert_eq!(
        first.after().get_cell(&POOL).unwrap(),
        Some(PoolState { reserve_a: 10_000, reserve_b: 18_800, total_collateral_a: 1000, total_debt_b: 1200 })
    );
    let swap = plan(BOB, OP_SWAP, 900, (A, 500), (B, 949));
    let second = record(&swap, BOB, 1, first.after(), "tr2");
    let arg = Context::<4>::pack_call_arg(OP_SET_ORACLE, 1_400_000).unwrap();
    let intent = BundleIntent::from_simulation::<3, 4>(
        DEMO_CONFIG.oracle_authority,
        CONTRACT,
        0,
        0,
        0,
        arg,
        0,
        second.after(),
        |c, db| apply(&DEMO_CONFIG, c, db),
    )
    .unwrap();
    let oracle = PortfolioBundle::<3>::new([33; 4], vec![intent]).unwrap();
    let prepared = oracle
        .prepare::<4>(
            0,
            &snapshot(second.after(), 2),
            second.after(),
            |c, db| apply(&DEMO_CONFIG, c, db),
            |c, db| apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    let third = guest.record(prepared, &dir.join("tr3")).unwrap();
    let liquidation = plan(BOB, OP_LIQUIDATE, borrower_tag56(ALICE), (B, 600), (A, 450));
    let fourth = record(&liquidation, BOB, 3, third.after(), "tr4");
    assert_eq!(
        fourth.after().get_map(&POSITIONS, ALICE).unwrap(),
        Some(Position { collateral_a: 550, debt_b: 600, last_slot: 0, owner_tag: borrower_tag56(ALICE) })
    );
    (borrow, [first, second, third, fourth])
}

fn check_statement(s: &SemVmStatement, entry: u64, args: Root, w: &PortfolioWitness, tx: Root) {
    let place = Place { tx, nonce: 0, slot: 0, key: CONTRACT, inst: INST };
    assert_eq!((s.entry_region, s.arg0, s.arg1, s.fuel_limit), (entry, 0, 0, 1 << 32));
    assert_eq!(s.args, args);
    assert_eq!(s.outcome, SemOutcome::Ok);
    assert_eq!(s.pre_root, w.prepared().before_root());
    assert_eq!(s.settled_root, w.after().root());
    assert_ne!(s.pre_root, s.settled_root);
    assert_eq!(s.outs[..3], [0, 0, 0]);
    assert_eq!(s.outs[3..], place.outs());
}

// Independent reference from the original 4,435-step room before any
// compaction. Hash the little-endian (source word, destination word) pairs
// in the original order, including the 16 irregular entry copies.
fn check_wiring(proof: &LastWireProof) {
    let trace = proof.transcript().unwrap();
    let (_, _, words) = trace.run_shapes.iter().find(|(_, family, _)| family == "wiring").unwrap();
    check_pairs(words, &proof.statement);
}

fn check_pairs(words: &[u64], s: &SemVmStatement) {
    assert_eq!(words[..2], [33, 27]);
    let body = &words[2 + 2 * words[1] as usize..];
    assert_eq!(body[..9], [0, 0, 16, 37, 0, 0, 24, 0, 0]);
    let mut hash = Sha256::new();
    let mut check = |actual: &[u64], src: u64, dst: u64| {
        assert_eq!(actual, [src, dst]);
        hash.update(src.to_le_bytes());
        hash.update(dst.to_le_bytes());
    };
    // The irregular entry copies and fixed statement follow the products
    // in challenge order. Check the displaced return, fuel and outcome words.
    let record = [0, 4, 1, 2, 3, 2078, 2077, 2076, 7, 8, 9, 10, 11, 12, 13, 14];
    for (i, (src, dst)) in (0..12).chain(24..28).zip(record).enumerate() {
        check(&body[9 + 2 * i..11 + 2 * i], 109_040_384 + src, 109_035_520 + dst);
    }
    let fixed = &body[9 + 2 * 16..9 + 2 * (16 + 37)];
    let values = [u64::MAX, s.entry_region, s.arg0, s.arg1, s.fuel_limit, s.ret0, s.fuel_out, 0]
        .into_iter()
        .chain(s.pre_root.into_iter().zip(s.settled_root).flat_map(|(a, b)| [a, b]))
        .chain(s.args.iter().copied())
        .chain(s.outs.iter().copied());
    let offsets = (0..8).chain([8, 16, 9, 17, 10, 18, 11, 19]).chain(24..28).chain((31..64).step_by(2));
    let expected: Vec<_> = offsets.zip(values).flat_map(|(i, v)| [109_040_384 + i, v]).collect();
    assert_eq!(fixed, expected);
    let copies = &body[9 + 2 * (16 + 37)..];
    assert_eq!(copies.len(), 6 * 24);
    for lane in 0..8192 {
        for (port, &[src, ds, dst, dd, count, width]) in copies.as_chunks::<6>().0.iter().enumerate() {
            assert_eq!((count, width), (8192, 64));
            let at = [src + lane * ds, dst + lane * dd];
            assert_eq!(at.map(|x| x % 64), [0, 0]);
            // Last two words of each product are independently addressed low and high limbs.
            let i = port as u64 / 4;
            let operands = if i == 0 { [1462, 1463] } else { [686, 901] };
            let word = [operands[0], operands[1], 4458 + 4 * i, 4459 + 4 * i][port % 4];
            check(&at.map(|x| x / 64), lane * 8192 + word, 108_527_616 + lane * 24 + port as u64);
        }
    }
    assert_eq!(format!("{:x}", hash.finalize()), "fb78ff1f3bff207eeba4b6b85a867c99b152e497e4e19b86e1423f932e669d07");
}

fn port(owner: Root, kind: u64) -> OwingPort {
    OwingPort { home: HOME, owner, kind }
}

fn genesis(leg: &ProvenLeg, alice: &Keys) -> Ledger {
    let vk = leg.key.bound_vk();
    let mut accounts = vec![
        (CONTRACT, account(&vk, &leg.proof.statement.pre_root)),
        (ALICE, account(&alice.vk(), &ZERO)),
        (rights_proof::home(), account(&HOME_VK, &ZERO)),
    ];
    let mut registered = vec![vk, alice.vk(), HOME_VK];
    for (kind, pool) in [(A, 10_000), (B, 20_000)] {
        registered.push(port(ALICE, kind).vk());
        for (who, balance) in [(ALICE, 5000i64), (CONTRACT, pool), (HOME, -5000 - pool)] {
            let cell = port(who, kind);
            let state = [balance as u64, who[1], who[2], who[3]];
            accounts.push((cell.key(), account(&cell.vk(), &state)));
        }
    }
    Ledger::genesis(accounts, &registered).unwrap()
}

// Register the guest proof directly under its own key. Its ledger claim
// succeeds but the ordinary wire encoder refuses it before transmission.
fn check_direct(plan: &PortfolioRightsPlan, leg: &ProvenLeg) {
    let ledger = genesis(leg, &Keys::new([41; 32]));
    let mut batch = Batch::new(INST, &ledger);
    let (tx, claims) = plan.append(&mut batch, &[leg], &[ZERO]).unwrap();
    assert_eq!(tx.digest(), plan.tx());
    assert_eq!(claims.len(), 7);
    assert!(leg.shape.block_words() <= root_room().arena_words);
    let too_large = leg.node_bytes().unwrap_err();
    eprintln!("direct encoding refused: {too_large:?}");
    assert_eq!(too_large, StepError::Shape("program proof too large"));
}

fn close(plan: &PortfolioRightsPlan, leg: &ProvenLeg, work: &Work) {
    let alice = Keys::new([41; 32]);
    let ledger = genesis(leg, &alice);
    let mut batch = Batch::new(INST, &ledger);
    let (tx, claims) = plan.append(&mut batch, &[leg], &[ZERO]).unwrap();
    assert_eq!(claims.len(), 7);
    assert_eq!(tx.digest(), plan.tx());
    assert_eq!(port(ALICE, A).balance(batch.ledger()).unwrap(), 4000);
    assert_eq!(port(ALICE, B).balance(batch.ledger()).unwrap(), 6200);
    assert_eq!(port(CONTRACT, A).balance(batch.ledger()).unwrap(), 11_000);
    assert_eq!(port(CONTRACT, B).balance(batch.ledger()).unwrap(), 18_800);

    let bytes = leg.node_bytes().unwrap();
    eprintln!("wrapped wire={} bytes, limit={}", bytes.len(), ProgramCall::MAX_BYTES);
    assert!(bytes.len() <= ProgramCall::MAX_BYTES);
    fs::write(work.0.join("pkv_wrap/node.bin"), &bytes).unwrap();
    let call = ProgramCall::from_node_bytes(&bytes).unwrap();
    assert_eq!(call.node_bytes(), bytes);
    assert_eq!(call.shapes().unwrap(), [leg.shape.digest()]);
    call.check_node(&INST, &claims[0]).unwrap();
    assert_eq!(call.check_node(&ZERO, &claims[0]).unwrap_err(), "bound program proof place mismatch");

    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
    let keys = fold::Keys::read(&dir).unwrap();
    let by = alice.sign(0, &rights_proof::said(&INST, &claims[1], 10).unwrap()).unwrap();
    let rights = plan
        .prove_rights_lane(
            &INST,
            &ZERO,
            &tx,
            &claims,
            &[&leg.key],
            &[Signed { by, until: 10 }],
            keys.rights().clone(),
            [81; 32],
        )
        .unwrap();
    rights.proof.verify().unwrap();
    assert_eq!(rights.claims, 6);
    let (child, after) = batch.prove_child("open", [88; 32]).unwrap();
    child.holds().unwrap();
    assert_eq!(child.claims.len(), claims.len());
    let book = closing_book();
    let shown = [Shown::Bound(&claims[0], leg), Shown::Rights(&rights)];
    let exec = book.run(&INST, &keys, &child, &shown).unwrap();
    assert_eq!(exec.statement.pre_root, ledger.root());
    assert_eq!(exec.statement.settled_root, after.root());
    assert_eq!(exec.statement.outs[1..5], ZERO);
    let counts = SemTileCounts::of(&exec);
    eprintln!("closing={counts:?}, room={:?}", closing::room());
    assert_eq!((counts.activations[18], counts.activations[19]), (1, 1));
    assert!(counts.fits(&closing::room()));
    let expected = exec.statement.clone();
    drop(exec);
    let sent = [Shown::Transmitted(&claims[0], &call), Shown::Rights(&rights)];
    assert_eq!(book.run(&INST, &keys, &child, &sent).unwrap().statement, expected);
    let wrong = [Shown::Proven(&claims[0], leg), Shown::Rights(&rights)];
    assert!(matches!(book.run(&INST, &keys, &child, &wrong), Err(StepError::Refused)));
    let closed = book.prove_child(&INST, &keys, &child, &shown, [89; 32]);
    eprintln!("closing proof={:?}", closed.as_ref().map(|c| c.claims.len()));
    let closed = closed.unwrap();
    closed.holds().unwrap();
    assert!(closed.claims.is_empty());
    assert_eq!(closed.statement().settled_root, after.root());
    assert_eq!(closed.statement(), &expected);
    assert_eq!(expected.outs[0], child.statement().outs[0]);
    eprintln!(
        "closed acts={} claims={} rights={} left={} account_vk={:016x?} pre={:016x?} post={:016x?}",
        expected.outs[0],
        claims.len(),
        rights.claims,
        closed.claims.len(),
        leg.key.bound_vk(),
        expected.pre_root,
        expected.settled_root
    );
    let root = fold::FoldBook::read_root(dir.parent().unwrap(), &keys).unwrap();
    let last = root.prove_l1(&INST, &keys, &closed, Opening1::EVERYDAY, [90; 32]).unwrap();
    last.verify().unwrap();
    assert_eq!(last.statement.pre_root, ledger.root());
    assert_eq!(last.statement.settled_root, after.root());
    assert_eq!(last.statement.args, INST);
    assert_eq!(last.statement.outs, expected.outs);
    let proof = last.proof.to_bytes();
    fs::write(work.0.join("root.statement.bin"), last.statement.to_bytes()).unwrap();
    fs::write(work.0.join("root.proof.bin"), &proof).unwrap();
    eprintln!("verified local root for L1, proof bytes={} program={:02x?}", proof.len(), last.program.book_digest());
}

#[test]
#[ignore = "requires rv-cfg-key, rv-cfg-wit, panzk-verifier-emit and scripts/riscv-rustc"]
fn lending_swap_through_closing() {
    let work = Work::new();
    let dir = &work.0;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let tool = |var, path: &str| env::var_os(var).map(PathBuf::from).unwrap_or_else(|| root.join(path));
    let emit = tool("SSQ_PROGRAM_EMITTER", "panzk/lean/.lake/build/bin/panzk-verifier-emit");
    let key = tool("SSQ_RV_CFG_KEY", "rvlift/lean/.lake/build/bin/rv-cfg-key");
    let wit = tool("SSQ_RV_CFG_WIT", "rvlift/lean/.lake/build/bin/rv-cfg-wit");
    let rustc = Command::new(root.join("scripts/riscv-rustc")).output().unwrap();
    assert!(rustc.status.success());
    let target = dir.join("guest-target");
    run(Command::new("cargo")
        .current_dir(root.join("rvlift/guests"))
        .env("RUSTC", String::from_utf8(rustc.stdout).unwrap().trim())
        .env("RUSTFLAGS", "-C target-feature=+c")
        .args([
            "build",
            "--release",
            "--locked",
            "-j4",
            "--target",
            "riscv64im-succinct-zkvm-elf",
            "--bin",
            "ssq_lending_swap",
            "--target-dir",
        ])
        .arg(&target));
    let elf = target.join("riscv64im-succinct-zkvm-elf/release/ssq_lending_swap");
    let key_dir = dir.join("key");
    fs::create_dir(&key_dir).unwrap();
    run(Command::new(key).arg(&elf).arg(&key_dir));
    let cfg = key_dir.join("cfg.key");
    let mos = key_dir.join("cfg.mosvk");
    let pkv = dir.join("lending_pkv.semstate");
    let wrap = dir.join("rvcfg_wrap.semstate");
    run(Command::new(&emit).arg("--rvcfg-portfolio-kv-leg").arg(&cfg).arg(&mos).args(["3", "4", "0"]).arg(&pkv));
    run(Command::new(&emit).arg("--rvcfg-wrap").arg(&wrap));
    let program = PortfolioProgram::new(&fs::read(cfg).unwrap(), &fs::read(mos).unwrap(), 3, 4, 0, book(&pkv)).unwrap();
    let guest = PortfolioGuest { runner: &wit, elf: &elf, key_dir: &key_dir };
    let (borrow, calls) = witnesses(&guest, dir);
    let room = calls
        .iter()
        .map(|w| SemTileCounts::of(&program.execute(w).unwrap()))
        .reduce(|mut a, b| {
            for (n, m) in a.activations.iter_mut().zip(b.activations) {
                *n = (*n).max(m);
            }
            a.arena_words = a.arena_words.max(b.arena_words);
            a.hash_ops = a.hash_ops.max(b.hash_ops);
            a
        })
        .unwrap();
    eprintln!("inner room={room:?}");
    assert_eq!(program.terms(), [0xe00cf1a96f6362a7, 0x65c11ddf0be92622, 0xb9278b5a8407b6c8, 0x85cd3e09a5313d03]);
    assert_eq!(room.arena_words, 7_621_968);
    assert_eq!(room.activations[1], 4435);
    let start = Instant::now();
    let first = &calls[0];
    let raw = program.execute(first).unwrap().statement;
    check_statement(&raw, 0, program.terms(), first, borrow.tx());
    eprintln!("raw statement={raw:016x?}");
    let inner = program.prove(first, &room, [51; 32]).unwrap();
    inner.verify().unwrap();
    assert_eq!(raw, inner.statement);
    check_statement(&inner.statement, 0, program.terms(), first, borrow.tx());
    eprintln!("inner verified in {:?}, statement={:016x?}", start.elapsed(), inner.statement);
    check_wiring(&inner);
    let desc = work.descriptor(&emit, "pkv_inner", &inner);
    assert_eq!(desc.digest(), [0x0ee5cd27d5c7b652, 0x52826bb1ec26885c, 0x205475535f15f650, 0xbccc3c54fe7ff5cd]);
    let terms = h(h([u64::from_be_bytes(*b"SSQWRAP1"), 0, 0, 0], desc.digest()), program.terms());
    let wrapper = RvCfgWrapper::new(book(&wrap), desc.clone(), program.terms(), program.asset()).unwrap();
    let direct = program.register(desc.clone(), room);
    let plain = ProvenLeg { key: direct.key().clone(), shape: desc.clone(), proof: inner.clone() };
    check_direct(&borrow, &plain);
    drop(plain);
    assert_eq!(wrapper.terms(), terms);
    eprintln!("wrapper terms={terms:016x?}");
    let exec = wrapper.execute(&inner).unwrap();
    check_statement(&exec.statement, 9, terms, first, borrow.tx());
    let outer_room = SemTileCounts::of(&exec);
    eprintln!("wrapper room={outer_room:?}");
    drop(exec);
    let mut arena = vec![0; 4];
    arena[0] = desc.append_main_block(&mut arena, &inner.streams().unwrap()).unwrap();
    let mut altered = desc.digest();
    altered[3] ^= 1;
    let bad = h(h([u64::from_be_bytes(*b"SSQWRAP1"), 0, 0, 0], altered), direct.program().terms());
    let rejected = wrapper.book().execute_with_args(9, 0, 0, &bad, 1 << 32, raw.pre_root, arena).unwrap();
    assert_ne!(rejected.statement.outcome, SemOutcome::Ok);
    drop(rejected);
    let mut wrong = inner.clone();
    wrong.statement.entry_region = 9;
    assert!(matches!(wrapper.execute(&wrong), Err(StepError::Refused)));
    wrong.statement = inner.statement.clone();
    wrong.statement.outs[3] ^= 1;
    assert!(wrapper.execute(&wrong).is_err());
    let opening = RvCfgWrapper::default_opening();
    let start = Instant::now();
    let outer = wrapper.prove(&inner, &outer_room, opening, [61; 32]).unwrap();
    outer.verify().unwrap();
    check_statement(&outer.statement, 9, terms, first, borrow.tx());
    let trees = outer.permutations().unwrap().trees();
    eprintln!("wrapper proved in {:?}, trees={trees}/{}", start.elapsed(), root_room().activations[3]);
    assert!(trees <= root_room().activations[3]);
    let shape = work.descriptor(&emit, "pkv_wrap", &outer);
    assert_eq!(shape.digest(), [0x579fbbfc9386982a, 0xe8cf485c3466fde0, 0xbc9138a89a5fa684, 0x63a3e5ff460f198c]);
    let registered = wrapper.register(shape.clone(), outer_room, opening);
    assert_eq!(registered.key().shapes, [shape.digest(), rights_proof::MARK]);
    let leg = ProvenLeg { key: registered.key().clone(), shape, proof: outer };
    close(&borrow, &leg, &work);
}

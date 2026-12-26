// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cross-program invocations of proved sBPF runs: a program that invokes SPL Token (its Transfer circuit,
//! no run), a program of its own (a second run) and the System program (a rule of the runtime), proved and
//! checked as one instruction; and the records and callees a verifier must refuse.
#![cfg(feature = "full")]

use dsig_binfield::{BinZkProfile, Destination};
use panzk_zkvm::sbpf_zk_exec::cpi::{
    Account, Callee, Caller, CalleeProof, CpiError, INVOKE_SIGNED_C, INVOKE_SIGNED_RUST, Instr, InstrAccount, Key,
    Outcome, Program, Programs, Reserved, RunProof, SYSTEM_PROGRAM, SbpfCallRecord, Txn, derive_address, execute,
    join, prove_run, run_program, serialize, verify_run,
};
use panzk_zkvm::sbpf_zk_exec::{
    SBPF_MM_HEAP_START as HEAP, SbpfVersion, SbpfZkError, execute_sparse_run, insn, pinned_sbpf_zk_exec_sparse_program, tape_digest,
};
use panzk_zkvm::sem_vm::SemHidingPolicy;

const V: SbpfVersion = SbpfVersion::V0;
/// `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` (Lean `SolanaLift.Transfer.programId`).
const TOKEN: Key = [
    0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac, 0x1c, 0xb4, 0x85,
    0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9,
];
const LOADER: Key = [3; 32];
const COUNTER: Key = [0xC0; 32];
/// `"vault"` and `"vault", "x"` derive addresses of this program; `"other"` hashes to a curve point.
const CALLER: Key = [0xCD; 32];
const SEED: &[u8] = b"vault";
const UNITS: u64 = 200_000;

// Positions of the transaction's accounts, which are also the caller's.
const SRC: usize = 0;
const DST: usize = 1;
const VAULT: usize = 2;
const COUNT: usize = 3;
const PAYER: usize = 4;
const PAID: usize = 5;

fn vault() -> Key {
    derive_address(&[SEED.to_vec()], &CALLER).expect("the seed gives an address")
}

fn token_account(mint: Key, owner: Key, amount: u64) -> Account {
    let mut data = vec![0u8; 165];
    data[..32].copy_from_slice(&mint);
    data[32..64].copy_from_slice(&owner);
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    Account { lamports: 2_039_280, data, owner: TOKEN, executable: false }
}

fn plain(lamports: u64) -> Account {
    Account { lamports, data: vec![], owner: SYSTEM_PROGRAM, executable: false }
}

fn program_account() -> Account {
    Account { lamports: 1, data: vec![0; 36], owner: LOADER, executable: true }
}

/// The transaction with the caller's instruction on the stack.
fn world() -> (Txn, Instr) {
    let mint = [0x33; 32];
    let table: [(Key, Account, bool, bool); 10] = [
        ([1; 32], token_account(mint, vault(), 1_000), true, false),
        ([2; 32], token_account(mint, [9; 32], 5), true, false),
        (vault(), plain(1), false, false),
        ([4; 32], Account { lamports: 10, data: 41u64.to_le_bytes().to_vec(), owner: COUNTER, executable: false }, true, false),
        ([5; 32], plain(50_000), true, true),
        ([6; 32], plain(7), true, false),
        (TOKEN, program_account(), false, false),
        (COUNTER, program_account(), false, false),
        (SYSTEM_PROGRAM, program_account(), false, false),
        (CALLER, program_account(), false, false),
    ];
    let accounts =
        table.iter().enumerate().map(|(index, t)| InstrAccount { index, writable: t.2, signer: t.3 }).collect();
    let instr = Instr { program: 9, accounts, data: vec![] };
    let mut txn = Txn {
        keys: table.iter().map(|t| t.0).collect(),
        accounts: table.iter().map(|t| t.1.clone()).collect(),
        stack: vec![],
        trace: 0,
        resize: 0,
        came: None,
    };
    txn.push(&instr).expect("a top-level instruction");
    (txn, instr)
}

/// `mut` heap the caller writes before it invokes.
#[derive(Default)]
struct Heap(Vec<u8>);

impl Heap {
    fn put(&mut self, bytes: &[u8]) -> u64 {
        let at = HEAP + self.0.len() as u64;
        self.0.extend_from_slice(bytes);
        self.0.resize(self.0.len().next_multiple_of(8), 0);
        at
    }

    fn words(&mut self, words: &[u64]) -> u64 {
        self.put(&words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>())
    }
}

/// What one invocation asks for, by positions of the caller's accounts.
struct Ask<'a> {
    c: bool,
    program: Key,
    metas: &'a [(usize, bool, bool)],
    data: Vec<u8>,
    seeds: &'a [&'a [u8]],
}

/// The arguments of one invocation, its structures written to `heap`.
fn arguments(heap: &mut Heap, txn: &Txn, instr: &Instr, ask: &Ask<'_>) -> [u64; 5] {
    let sr = serialize(txn, instr).expect("serializes");
    let data = heap.put(&ask.data);
    let (n, len) = (ask.metas.len() as u64, ask.data.len() as u64);
    let mut metas = Vec::new();
    let mut infos = Vec::new();
    for &(i, writable, signer) in ask.metas {
        let p = sr.places[i];
        if ask.c {
            metas.extend_from_slice(&p.key.to_le_bytes());
            metas.extend_from_slice(&[writable as u8, signer as u8, 0, 0, 0, 0, 0, 0]);
            infos.extend_from_slice(&[p.key, p.lamports, p.len as u64, p.data, p.owner, u64::MAX, 0]);
        } else {
            metas.extend_from_slice(&txn.keys[i]);
            metas.extend_from_slice(&[signer as u8, writable as u8]);
            let lamports = heap.words(&[1, 1, 0, p.lamports]);
            let data = heap.words(&[1, 1, 0, p.data, p.len as u64]);
            infos.extend_from_slice(&[p.key, lamports, data, p.owner, u64::MAX, 0]);
        }
    }
    let metas = heap.put(&metas);
    let infos = heap.words(&infos);
    let at = if ask.c {
        let program = heap.put(&ask.program);
        heap.words(&[program, metas, n, data, len])
    } else {
        let at = heap.words(&[metas, n, n, data, len, len]);
        heap.put(&ask.program);
        at
    };
    let list: Vec<u64> = ask.seeds.iter().flat_map(|s| [heap.put(s), s.len() as u64]).collect();
    let (seeds, signers) = if list.is_empty() {
        (0, 0)
    } else {
        let one = heap.words(&list);
        (heap.words(&[one, ask.seeds.len() as u64]), 1)
    };
    [at, infos, n, seeds, signers]
}

/// A program that writes the structures of `asks`, makes each invocation and returns zero.
fn invoking(txn: &Txn, instr: &Instr, asks: &[Ask<'_>]) -> Program {
    invoking_after(vec![], txn, instr, asks)
}

/// The same after `code`, which falls through.
fn invoking_after(mut code: Vec<u64>, txn: &Txn, instr: &Instr, asks: &[Ask<'_>]) -> Program {
    let mut heap = Heap::default();
    let calls: Vec<([u64; 5], bool)> = asks.iter().map(|a| (arguments(&mut heap, txn, instr, a), a.c)).collect();
    code.extend(insn::lddw(1, HEAP));
    for (i, w) in heap.0.chunks(8).enumerate() {
        let w = u64::from_le_bytes(w.try_into().unwrap());
        if w != 0 {
            code.extend(insn::lddw(2, w));
            code.push(insn::stxdw(V, 1, 2, 8 * i as i16));
        }
    }
    for (args, c) in calls {
        for (r, a) in args.into_iter().enumerate() {
            code.extend(insn::lddw(r as u8 + 1, a));
        }
        code.push(insn::syscall(if c { INVOKE_SIGNED_C } else { INVOKE_SIGNED_RUST }));
    }
    code.extend([insn::mov64_imm(0, 0), insn::exit()]);
    Program::new(V, code, 0, vec![])
}

/// `*(u64 *)account[0].data += 1`.
fn counter() -> Program {
    let code = vec![
        insn::ldxdw(V, 2, 1, 96),
        insn::add64_imm(2, 1),
        insn::stxdw(V, 1, 2, 96),
        insn::mov64_imm(0, 0),
        insn::exit(),
    ];
    Program::new(V, code, 0, vec![])
}

fn programs(caller: Program) -> Programs {
    Programs { deployed: vec![(CALLER, caller), (COUNTER, counter())], token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT }
}

fn transfer(amount: u64) -> Vec<u8> {
    [&[3u8][..], &amount.to_le_bytes()].concat()
}

fn lamports(amount: u64) -> Vec<u8> {
    [&[2u8, 0, 0, 0][..], &amount.to_le_bytes()].concat()
}

const TOKEN_METAS: [(usize, bool, bool); 3] = [(SRC, true, false), (DST, true, false), (VAULT, false, true)];

fn token_ask(c: bool) -> Ask<'static> {
    Ask { c, program: TOKEN, metas: &TOKEN_METAS, data: transfer(250), seeds: &[SEED] }
}

fn three_asks() -> [Ask<'static>; 3] {
    [
        token_ask(true),
        Ask { c: false, program: COUNTER, metas: &[(COUNT, true, false)], data: vec![1, 2, 3], seeds: &[] },
        Ask {
            c: true,
            program: SYSTEM_PROGRAM,
            metas: &[(PAYER, true, true), (PAID, true, false)],
            data: lamports(1_234),
            seeds: &[],
        },
    ]
}

fn u64_in(a: &Account, at: usize) -> u64 {
    u64::from_le_bytes(a.data[at..at + 8].try_into().unwrap())
}

#[track_caller]
fn check_effects(txn: &Txn) {
    let a = &txn.accounts;
    assert_eq!((u64_in(&a[SRC], 64), u64_in(&a[DST], 64)), (750, 255));
    assert_eq!(u64_in(&a[COUNT], 0), 42);
    assert_eq!((a[PAYER].lamports, a[PAID].lamports), (48_766, 1_241));
}

/// The records of `asks`, or why the program's run stops.
fn records(asks: &[Ask<'_>]) -> Result<Vec<SbpfCallRecord>, SbpfZkError> {
    let (txn, instr) = world();
    let p = programs(invoking(&txn, &instr, asks));
    let mut callee = |t: &Txn, i: &Instr, u: u64| native(&p, t, i, u);
    run_program(&p.deployed[0].1, &txn, &instr, UNITS, (&p.reserved, Some(&p.rent)), &mut callee).map(|r| r.0.sys.calls)
}

fn native(p: &Programs, t: &Txn, i: &Instr, u: u64) -> Result<Outcome, CpiError> {
    execute(p, t, i, u).map_err(|e| match e {
        SbpfZkError::Cpi(e) => e,
        e => panic!("{e:?}"),
    })
}

/// `join` of the first record of a run, for the caller as it starts.
fn join_first(r: &SbpfCallRecord, callee: Option<&mut Callee<'_>>) -> Result<Txn, CpiError> {
    let (txn, instr) = world();
    let p = programs(counter());
    let sr = serialize(&txn, &instr).unwrap();
    let caller = Caller { txn: &txn, instr: &instr, input: &sr, reserved: &p.reserved, units: UNITS - r.spent };
    match callee {
        Some(c) => join(&caller, r, c),
        None => join(&caller, r, &mut |t, i, u| native(&p, t, i, u)),
    }
}

/// Change byte `at` of guest memory in every chunk the record read there.
fn tamper(r: &SbpfCallRecord, at: u64, f: impl Fn(u8) -> u8) -> SbpfCallRecord {
    let mut r = r.clone();
    let mut hit = false;
    for (va, b) in &mut r.reads {
        if (*va..*va + b.len() as u64).contains(&at) {
            let k = (at - *va) as usize;
            b[k] = f(b[k]);
            hit = true;
        }
    }
    assert!(hit, "the record read {at:#x}");
    r
}

/// Little-endian word of guest memory the record read.
fn word(r: &SbpfCallRecord, at: u64) -> u64 {
    let (va, b) =
        r.reads.iter().find(|(va, b)| *va <= at && at + 8 <= *va + b.len() as u64).expect("the record read it");
    let k = (at - va) as usize;
    u64::from_le_bytes(b[k..k + 8].try_into().unwrap())
}

fn hex(b: &[u8]) -> String {
    if b.is_empty() { "-".into() } else { b.iter().map(|x| format!("{x:02x}")).collect() }
}

fn case_txn(t: &Txn) -> String {
    let mut s = format!("{}", t.keys.len());
    for (k, a) in t.keys.iter().zip(&t.accounts) {
        s += &format!(" {} {} {} {} {}", hex(k), a.lamports, hex(&a.owner), a.executable as u8, hex(&a.data));
    }
    s += &format!(" {} {} {}", t.resize, t.trace, t.stack.len());
    for f in t.stack.iter().rev() {
        s += &format!(" {} {} {} {}", f.instr.program, f.start_lamports, hex(&f.instr.data), f.instr.accounts.len());
        for a in &f.instr.accounts {
            s += &format!(" {} {} {}", a.index, a.writable as u8, a.signer as u8);
        }
    }
    s
}

/// One line of the cases Lean's own join decides (`solana-lift/lean/SolanaCpiJoin.lean`): the record, the
/// caller, and the callee's outcome from the honest run.
fn case(name: &str, joins: bool, r: &SbpfCallRecord, before: &Txn, units: u64, callee: &(Txn, u64), after: &Txn) -> String {
    let mut s = format!("{name} {} {units} {}", joins as u8, r.number);
    for x in r.args.iter().chain(&[r.spent, r.units, r.r0]) {
        s += &format!(" {x}");
    }
    for side in [&r.reads, &r.writes] {
        s += &format!(" {}", side.len());
        for (va, b) in side {
            s += &format!(" {va} {}", hex(b));
        }
    }
    s + &format!(" {} {} {} {}\n", case_txn(before), callee.1, case_txn(&callee.0), case_txn(after))
}

/// Records of honest runs and changed ones, with this module's decision on each, for Lean's join to decide:
/// written to the file `SBPF_CPI_CASES` names.
#[test]
fn cases_for_lean() {
    let (txn, instr) = world();
    let asks = three_asks();
    let p = programs(invoking(&txn, &instr, &asks));
    let mut both = records(&asks).unwrap();
    both.push(records(&[token_ask(false)]).unwrap().remove(0));
    let sr = serialize(&txn, &instr).unwrap();
    let mut out = String::new();
    let mut now = txn.clone();
    for (n, r) in both.iter().enumerate() {
        let before = if n == 3 { txn.clone() } else { now.clone() };
        let units = UNITS - r.spent;
        let mut left = None;
        let decide = |r: &SbpfCallRecord, left: &mut Option<(Txn, u64)>| {
            let caller = Caller { txn: &before, instr: &instr, input: &sr, reserved: &p.reserved, units };
            join(&caller, r, &mut |t, i, u| {
                let (t, used) = native(&p, t, i, u)?;
                let mut popped = t.clone();
                popped.pop()?;
                *left = Some((popped, u - used));
                Ok((t, used))
            })
        };
        let after = decide(r, &mut left).expect("an honest record joins");
        let callee = left.expect("the callee ran");
        out += &case(&format!("call-{n}"), true, r, &before, units, &callee, &after);
        now = if n == 3 { now } else { after.clone() };
        // Every slice it read, one bit off, and what it says it did.
        let mut others = Vec::new();
        for k in 0..r.reads.len() {
            for at in [0, r.reads[k].1.len() / 2, r.reads[k].1.len() - 1] {
                let mut x = r.clone();
                x.reads[k].1[at] ^= 1;
                others.push((format!("call-{n}-read-{k}-{at}"), x));
            }
            let mut x = r.clone();
            x.reads.remove(k);
            others.push((format!("call-{n}-without-read-{k}"), x));
        }
        for k in 0..r.writes.len() {
            let mut x = r.clone();
            x.writes[k].1[0] ^= 1;
            others.push((format!("call-{n}-write-{k}"), x));
        }
        others.push((format!("call-{n}-units"), SbpfCallRecord { units: r.units + 1, ..r.clone() }));
        others.push((format!("call-{n}-r0"), SbpfCallRecord { r0: 1, ..r.clone() }));
        for (name, x) in others {
            // Lean's case has one outcome for the callee: only changes that leave its question alone, or are
            // refused before it, compare.
            let mut asked = None;
            let got = decide(&x, &mut asked);
            match got {
                Ok(t) if asked.as_ref() == Some(&callee) => out += &case(&name, true, &x, &before, units, &callee, &t),
                Err(CpiError::Callee(_)) | Ok(_) => {}
                Err(_) => out += &case(&name, false, &x, &before, units, &callee, &after),
            }
        }
    }
    println!("{} cases", out.lines().count());
    if let Ok(path) = std::env::var("SBPF_CPI_CASES") {
        std::fs::write(path, out).unwrap();
    }
}

#[test]
fn records_join() {
    let (txn, instr) = world();
    let p = programs(invoking(&txn, &instr, &three_asks()));
    let mut callee = |t: &Txn, i: &Instr, u: u64| native(&p, t, i, u);
    let (input, after, used) =
        run_program(&p.deployed[0].1, &txn, &instr, UNITS, (&p.reserved, Some(&p.rent)), &mut callee).expect("runs");
    check_effects(&after);
    let calls = &input.sys.calls;
    assert_eq!(calls.len(), 3);
    // Each record joins for the caller the ones before it left, from its own slices alone.
    let sr = serialize(&txn, &instr).unwrap();
    let mut now = txn.clone();
    for r in calls {
        let caller = Caller { txn: &now, instr: &instr, input: &sr, reserved: &p.reserved, units: UNITS - r.spent };
        now = join(&caller, r, &mut |t, i, u| native(&p, t, i, u)).expect("joins");
        let bytes: usize = r.reads.iter().chain(&r.writes).map(|c| c.1.len()).sum();
        println!("call {:#x}: {} units, {} slices, {bytes} bytes", r.number, r.units, r.reads.len() + r.writes.len());
        assert!(bytes < 1_600, "the record holds only what the syscall looked at");
    }
    check_effects(&now);
    println!("{used} units, input of {} bytes", input.layout.input_len);
}

/// Both argument layouts make the same instruction of the same program.
#[test]
fn both_layouts_agree() {
    let [c, rust] = [true, false].map(|c| records(&[token_ask(c)]).expect("runs").remove(0));
    assert_eq!(join_first(&c, None).unwrap(), join_first(&rust, None).unwrap());
    assert_eq!((c.number, rust.number), (INVOKE_SIGNED_C, INVOKE_SIGNED_RUST));
}

#[test]
fn refuses_escalation() {
    // The vault is read-only in the caller: a callee may not have it writable.
    for c in [true, false] {
        let metas = [(SRC, true, false), (DST, true, false), (VAULT, true, true)];
        let ask = Ask { metas: &metas, ..token_ask(c) };
        assert_eq!(records(&[ask]), Err(SbpfZkError::Cpi(CpiError::PrivilegeEscalation)));
    }
    // The same record with the flag set after the run.
    let r = records(&[token_ask(true)]).unwrap().remove(0);
    let metas = word(&r, r.args[0] + 8);
    let bad = tamper(&r, metas + 2 * 16 + 8, |_| 1);
    assert_eq!(join_first(&bad, None), Err(CpiError::PrivilegeEscalation));
}

#[test]
fn refuses_forged_signer() {
    // The vault does not sign for the caller, and only its own seed derives it.
    let escalates = CpiError::PrivilegeEscalation;
    for (seeds, e) in [
        (&[][..], escalates.clone()),
        (&[SEED, b"x"], escalates),
        (&[b"other".as_slice()], CpiError::Limit("signer seeds")),
    ] {
        assert_eq!(records(&[Ask { seeds, ..token_ask(true) }]), Err(SbpfZkError::Cpi(e)));
    }
    let r = records(&[token_ask(true)]).unwrap().remove(0);
    let none = SbpfCallRecord { args: [r.args[0], r.args[1], r.args[2], 0, 0], ..r.clone() };
    assert_eq!(join_first(&none, None), Err(CpiError::PrivilegeEscalation));
}

#[test]
fn refuses_moved_account_info() {
    // SIMD-0459: the pointers of an account info are the ones the loader serialized.
    let r = records(&[token_ask(true)]).unwrap().remove(0);
    let at = r.args[1];
    for (off, what) in [(0, "key"), (8, "lamports"), (24, "data"), (32, "owner")] {
        let e = join_first(&tamper(&r, at + off, |b| b ^ 8), None).unwrap_err();
        // A key pointer elsewhere is not even a slice of this record.
        let outside = off == 0 && e == CpiError::OutsideRecord;
        assert!(outside || e == CpiError::AccountInfoPointer(what), "{what}: {e:?}");
    }
    let r = records(&[token_ask(false)]).unwrap().remove(0);
    let data = word(&r, r.args[1] + 16) + 24;
    assert_eq!(join_first(&tamper(&r, data, |b| b ^ 8), None), Err(CpiError::AccountInfoPointer("data")));
}

#[test]
fn refuses_unbalanced_lamports() {
    let r = records(&[token_ask(true)]).unwrap().remove(0);
    let p = programs(counter());
    // The callee makes a lamport.
    let mut mint = |t: &Txn, i: &Instr, u: u64| {
        native(&p, t, i, u).map(|(mut t, used)| {
            t.accounts[SRC].lamports += 1;
            (t, used)
        })
    };
    assert_eq!(join_first(&r, Some(&mut mint)), Err(CpiError::UnbalancedInstruction));
    // The caller made one before it invoked.
    let (txn, instr) = world();
    let at = serialize(&txn, &instr).unwrap().places[SRC].lamports;
    assert_eq!(join_first(&tamper(&r, at, |b| b + 1), None), Err(CpiError::UnbalancedInstruction));
}

#[test]
fn refuses_other_records() {
    let r = records(&[token_ask(true)]).unwrap().remove(0);
    join_first(&r, None).expect("the record joins");
    let is = |r: SbpfCallRecord, e| assert_eq!(join_first(&r, None), Err(e));
    is(SbpfCallRecord { units: r.units + 1, ..r.clone() }, CpiError::Record("units"));
    is(SbpfCallRecord { r0: 1, ..r.clone() }, CpiError::Record("r0"));
    let mut w = r.clone();
    w.writes.last_mut().unwrap().1[0] ^= 1;
    is(w, CpiError::Record("writes"));
    let mut short = r.clone();
    short.reads.pop();
    is(short, CpiError::OutsideRecord);
    // More than the balance: the circuit has no such instance.
    let over = Ask { data: transfer(1_001), ..token_ask(true) };
    let e = CpiError::Callee("not a Transfer the token program makes");
    assert_eq!(records(&[over]), Err(SbpfZkError::Cpi(e)));
}

/// The three callees in one proved instruction.
#[test]
fn proves_and_verifies() {
    let (txn, instr) = world();
    let p = programs(invoking(&txn, &instr, &three_asks()));
    let profile = BinZkProfile::Everyday80;
    let t = std::time::Instant::now();
    let (run, (after, used)) = prove_run(&p, &txn, &instr, UNITS, profile, [7; 32]).expect("proves");
    println!("proved in {:?}: {used} units, {} bytes for the caller", t.elapsed(), run.proof.proof_byte_len());
    check_effects(&after);
    assert!(matches!(
        [&run.calls[0].1, &run.calls[1].1, &run.calls[2].1],
        [CalleeProof::Token(_), CalleeProof::Run(_), CalleeProof::System]
    ));
    let t = std::time::Instant::now();
    let got = verify_run(&p, &txn, &instr, UNITS, profile, &run).expect("verifies");
    println!("verified in {:?}", t.elapsed());
    assert_eq!(got, (after, used));

    // Records other than the ones the run's statement names.
    let refused = |run: &RunProof, e: CpiError| assert_eq!(verify_run(&p, &txn, &instr, UNITS, profile, run), Err(e));
    let transcript = CpiError::Statement("call records");
    let mut bad = run.clone();
    bad.calls[0].0.units += 1;
    refused(&bad, transcript.clone());
    let mut bad = run.clone();
    bad.calls.swap(0, 1);
    refused(&bad, transcript.clone());
    let mut bad = run.clone();
    bad.calls.pop();
    refused(&bad, transcript.clone());
    // The records' digest put into the statement to match: then the proof is of another statement.
    let tape: Vec<SbpfCallRecord> = bad.calls.iter().map(|c| c.0.clone()).collect();
    bad.proof.public_io.calls_digest = tape_digest(&tape);
    refused(&bad, CpiError::Statement("proof of the run"));
    // The answer for one callee offered for another.
    let mut bad = run.clone();
    bad.calls[0].1 = run.calls[1].1.clone();
    assert!(verify_run(&p, &txn, &instr, UNITS, profile, &bad).is_err());
    // Another depth, which `sol_get_stack_height` would have answered.
    let mut deeper = txn.clone();
    deeper.stack.insert(0, deeper.stack[0].clone());
    let e = CpiError::Statement("program or entry state");
    assert_eq!(verify_run(&p, &deeper, &instr, UNITS, profile, &run), Err(e));
    // Another world: the source holds more than the proof's statement says.
    let mut other = txn.clone();
    other.accounts[SRC].data[64] ^= 1;
    assert!(verify_run(&p, &other, &instr, UNITS, profile, &run).is_err());
}

/// The three callees' instruction proved inside a GPU scope: the device runs the commitments and
/// openings, nothing falls back to the CPU, and the receiver accepts the proof. A hiding proof
/// mixes fresh system randomness into its masks (`SemRandomness::CallerEntropy`), so its bytes
/// differ from run to run on either device; the byte parity of this program on the GPU is
/// `vulkan_semvm_parity`'s `sbpf_shard_zk_proof_made_on_the_gpu_has_the_cpu_bytes`. Prints both
/// provers' wall times.
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs a Vulkan GPU"]
fn proves_on_the_gpu() {
    use dsig_slab::gpu::{GpuService, try_with_gpu};
    let service = match GpuService::start() {
        Ok(s) => s,
        Err(e) => {
            assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}");
            return;
        }
    };
    let (txn, instr) = world();
    let p = programs(invoking(&txn, &instr, &three_asks()));
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let t = std::time::Instant::now();
        let (cpu, _) = prove_run(&p, &txn, &instr, UNITS, profile, [7; 32]).expect("proves on the CPU");
        let cpu_ms = t.elapsed().as_secs_f64() * 1e3;
        verify_run(&p, &txn, &instr, UNITS, profile, &cpu).expect("the receiver accepts the CPU's proof");
        let t = std::time::Instant::now();
        let (proved, stats) = try_with_gpu(&service.client(), || prove_run(&p, &txn, &instr, UNITS, profile, [7; 32])).expect("a GPU scope");
        let gpu_ms = t.elapsed().as_secs_f64() * 1e3;
        let (gpu, _) = proved.expect("proves on the GPU");
        assert_eq!(stats.cpu_fallbacks, 0, "{profile:?}");
        assert!(stats.binpcs_commits >= 1 && stats.binpcs_opens >= 1, "{profile:?}: {stats:?}");
        verify_run(&p, &txn, &instr, UNITS, profile, &gpu).expect("the receiver accepts the GPU's proof");
        println!(
            "cpi join {profile:?}: CPU {cpu_ms:.1} ms, GPU {gpu_ms:.1} ms; {} commits, {} opens, {} dense sessions, {} zerocheck regions, {} lane folds",
            stats.binpcs_commits, stats.binpcs_opens, stats.dense_sessions_started, stats.zerocheck_regions, stats.lane_folds
        );
    }
}

/// A constant-product swap in eight ticks, each quoting `out = y * in / (x + in)` after a 30 basis point fee, and then the
/// token program's Transfer: a short hook of an exchange.
fn hook(txn: &Txn, instr: &Instr) -> Program {
    let mut code = vec![insn::mov64_imm(6, 1_000_000), insn::mov64_imm(7, 2_000_000), insn::mov64_imm(8, 0), insn::mov64_imm(9, 8)];
    let body = [
        insn::mov64_imm(2, 5_000),
        insn::mul64_imm(V, 2, 9_970),
        insn::div64_imm(V, 2, 10_000),
        insn::mov64_reg(3, 7),
        insn::mul64_reg(V, 3, 2),
        insn::add64_reg(6, 2),
        insn::div64_reg(V, 3, 6),
        insn::sub64_reg(7, 3),
        insn::add64_reg(8, 3),
        insn::add64_imm(9, -1),
    ];
    code.extend(body);
    code.push(insn::jne_imm(9, 0, -(body.len() as i16) - 1));
    invoking_after(code, txn, instr, &[token_ask(true)])
}

/// What the hook's proof costs and where its table's words go. The table is a function of the run alone and takes the least plan
/// that holds it; a book or a prover that sends it up a size fails here.
#[test]
fn a_short_hook() {
    let (txn, instr) = world();
    let p = programs(hook(&txn, &instr));
    let mut callee = |t: &Txn, i: &Instr, u: u64| native(&p, t, i, u);
    let program = &p.deployed[0].1;
    let (input, _, _) = run_program(program, &txn, &instr, UNITS, (&p.reserved, Some(&p.rent)), &mut callee).expect("runs");
    let (trace, _, exec) = execute_sparse_run(&input, program.sparse_image()).expect("the book runs");
    let book = pinned_sbpf_zk_exec_sparse_program().unwrap();
    assert!(trace.pcs.len() < 200, "a short hook");
    println!(
        "{} instructions, {} words touched, {} arena words, {} hashes, activations {:?}",
        trace.pcs.len(), trace.slots.len(), exec.arena_words.len(), exec.hash_ops.len(), exec.activation_counts
    );
    let layout = book.zk_layout(&exec).unwrap();
    let mut parts: Vec<(usize, String)> = layout
        .segments()
        .iter()
        .map(|g| {
            let region = g.name.strip_prefix('r').and_then(|k| k.parse::<usize>().ok()).map_or("", |k| book.regions()[k].name.as_str());
            (layout.segment_data_bits(layout.id(&g.name).unwrap()) / 64, format!("{} {region}", g.name))
        })
        .collect();
    parts.sort();
    for (words, name) in parts.iter().rev() {
        println!("  {words:>6} words  {name}");
    }
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let s = book.zk_opening_shape(&exec, &SemHidingPolicy::new(profile, Destination::Offchain)).unwrap();
        println!(
            "{profile:?}: table 2^{} bits, rate 1/2^{}, {} queries; {} words of table, {} of masks, room for {}",
            s.params.bit_vars, s.params.log_inv_rate, s.params.queries, s.data_words, s.bank_words, s.caller_words
        );
        assert!(s.params.bit_vars <= 25, "the hook's table went up a size");
        let mut best = [f64::MAX; 3];
        for i in 0..3 {
            let mut t = std::time::Instant::now();
            let mut lap = |k: usize| {
                best[k] = best[k].min(t.elapsed().as_secs_f64() * 1e3);
                t = std::time::Instant::now();
            };
            execute_sparse_run(&input, program.sparse_image()).unwrap();
            lap(0);
            let (run, out) = prove_run(&p, &txn, &instr, UNITS, profile, [i; 32]).expect("proves");
            lap(1);
            assert_eq!(verify_run(&p, &txn, &instr, UNITS, profile, &run).expect("verifies"), out);
            lap(2);
            if i == 0 {
                println!("  {} bytes", run.proof.proof_byte_len());
            }
        }
        println!("  execute {:.1} ms, prove {:.1} ms, verify {:.1} ms", best[0], best[1], best[2]);
    }
}

#[path = "sbpf_cpi_join/fission.rs"]
mod fission;

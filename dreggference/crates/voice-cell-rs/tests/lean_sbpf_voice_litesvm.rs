//! The Lean-compiled principal registry and voice cell, and the voice's Rust comparator, run in
//! the Solana runtime.
//!
//! `solana-lift-cell` (solana-lift/lean/SolanaLiftCell.lean) compiles with trjitt's
//! `compileToElf` the registry's program `Principal.regProgram ROOT` and the voice's
//! `voiceCell REGISTRY` (`SolanaLift.Compile.Cells`), writing each sBPF v3 ELF with its
//! `stepBound`, and writes vectors whose expected cells are computed by `Voice.step` itself for
//! the cell at `CELL`, the principal words 1 and 2 and a Clock slot. This test deploys the three
//! programs in LiteSVM with the mainnet feature set (`LiteSVM::new`), creates the registry's root
//! account and two principal accounts, and registers two signers through the registry's program:
//! each principal account then holds its signer's key and the words 1 and 2. It sets the Clock to
//! the vectors' slot and sends every vector to the Lean program and to this crate's Rust program
//! with the accounts of a cell call (the signer, its principal account, the cell, the Clock) and
//! the call's words as instruction data.
//!
//! It checks: the registration (and that a second registration of an account fails with code 1,
//! and an instruction naming another account as the root with code 6, both changing nothing);
//! for every vector, that the Lean program's cell is the vector's byte for byte with every other
//! account unchanged, or that the program failed with the vector's code (1 for a tag naming no
//! operation, 18 for an open naming another cell) and changed nothing; that the Rust program
//! agrees; that each check of `cellPre` fails with its own code and changes nothing when its
//! condition is broken; and that the Lean programs' compute units are at most the `stepBound`s
//! written beside their ELFs. Run with `--nocapture` for the tables.
//!
//! Files: `VOICE_LEAN_SO`, `VOICE_RS_SO`, `REGISTRY_LEAN_SO`, `VOICE_VECTORS`, else
//! `artifacts/voice_cell_lean.so`, `artifacts/voice_cell_rs.so`,
//! `artifacts/principal_registry_lean.so` (each Lean ELF with its `.stepbound`) and
//! `artifacts/voice_cell.vectors` beside this crate's manifest.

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

const fn seq32(first: u8) -> [u8; 32] {
    let mut a = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        a[i] = first + i as u8;
        i += 1;
    }
    a
}

/// The addresses of the test deployment. A deployment chooses its own and recompiles: the
/// registry's program address is compiled into the voice programs (`solana-lift-cell voice
/// <registry>` in scripts/artifacts.tsv, job dregg/voice-cell-lean, and `voice_cell_rs::REGISTRY`),
/// the root account's into the registry's program (`solana-lift-cell registry <root>`), and the
/// cell's is in the vectors (`solana-lift-cell vectors voice <cell> 1 2 <slot>`).
const REGISTRY: Address = Address::new_from_array(voice_cell_rs::REGISTRY);
const ROOT: Address = Address::new_from_array(seq32(0x40));
const CELL: Address = Address::new_from_array(seq32(0x80));

const LEAN_VOICE: Address = Address::new_from_array([0xA5; 32]);
const RUST_VOICE: Address = Address::new_from_array([0xB5; 32]);
/// The two principal accounts the test registers.
const PA: Address = Address::new_from_array([0x61; 32]);
const PB: Address = Address::new_from_array([0x62; 32]);
/// An account of the registry with a counter, at another address than the root.
const OTHER_ROOT: Address = Address::new_from_array([0x63; 32]);
/// A third principal account of zeros.
const PC: Address = Address::new_from_array([0x64; 32]);
/// A principal account's bytes in an account the registry does not own.
const COPY: Address = Address::new_from_array([0x65; 32]);
/// The Clock's bytes and owner at another address.
const OTHER_CLOCK: Address = Address::new_from_array([0x66; 32]);
const EXTRA: Address = Address::new_from_array([0x33; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const CLOCK: Address = solana_sdk_ids::sysvar::clock::ID;
const SOL: u64 = 1_000_000_000;
/// The result word before the call: the program zeroes it before it runs the class.
const STALE_RESULT: u64 = 0x5a5a_5a5a_5a5a_5a5a;

/// What the cell's program does with a vector's call.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Expect {
    Ok,
    Code(u32),
}

/// One line of `solana-lift-cell vectors voice`.
struct Vector {
    name: String,
    state: Vec<u64>,
    call: Vec<u64>,
    /// The ten cell words `Voice.step` gives, or `None` when the tag names no operation.
    cells: Option<Vec<u64>>,
    program: Expect,
}

fn words(field: &str) -> Vec<u64> {
    field.split_whitespace().map(|w| w.parse().unwrap_or_else(|e| panic!("word {w:?}: {e}"))).collect()
}

fn vectors(text: &str) -> Vec<Vector> {
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split(';').collect();
            assert_eq!(f.len(), 5, "vector line {l:?}");
            let program = match f[4] {
                "ok" => Expect::Ok,
                s => Expect::Code(
                    s.strip_prefix("code ")
                        .and_then(|c| c.parse().ok())
                        .unwrap_or_else(|| panic!("vector line {l:?}: program {s:?}")),
                ),
            };
            let v = Vector {
                name: f[0].to_string(),
                state: words(f[1]),
                call: words(f[2]),
                cells: if f[3] == "none" { None } else { Some(words(f[3])) },
                program,
            };
            assert_eq!((v.state.len(), v.call.len()), (9, 15), "vector line {l:?}");
            match &v.cells {
                Some(c) => assert_eq!(c.len(), 10, "vector line {l:?}"),
                None => assert_eq!(v.program, Expect::Code(1), "vector line {l:?}"),
            }
            v
        })
        .collect()
}

fn bytes(ws: &[u64]) -> Vec<u8> {
    ws.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn word(d: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(d[off..off + 8].try_into().unwrap())
}

fn owned(data: Vec<u8>, owner: Address) -> Account {
    Account { lamports: SOL, data, owner, executable: false, rent_epoch: 0 }
}

fn custom(code: u32) -> Result<(), TransactionError> {
    Err(TransactionError::InstructionError(0, InstructionError::Custom(code)))
}

fn outcome(r: &Result<(), TransactionError>) -> String {
    match r {
        Ok(()) => "ok".to_string(),
        Err(TransactionError::InstructionError(_, InstructionError::Custom(c))) => format!("code {c}"),
        Err(e) => format!("{e:?}"),
    }
}

fn file(var: &str, name: &str) -> PathBuf {
    std::env::var_os(var)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts").join(name))
}

fn read(path: &PathBuf) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()))
}

/// The `stepBound` written beside a Lean ELF, `None` when its control-flow graph has a cycle.
fn step_bound(elf: &PathBuf) -> Option<u64> {
    let path = PathBuf::from(format!("{}.stepbound", elf.display()));
    match String::from_utf8(read(&path)).unwrap().trim() {
        "none" => None,
        s => Some(s.parse().unwrap_or_else(|e| panic!("{}: {s:?}: {e}", path.display()))),
    }
}

struct Elfs {
    lean: Vec<u8>,
    rust: Vec<u8>,
    registry: Vec<u8>,
    voice_bound: Option<u64>,
    registry_bound: Option<u64>,
}

fn elfs() -> Elfs {
    let lean = file("VOICE_LEAN_SO", "voice_cell_lean.so");
    let rust = file("VOICE_RS_SO", "voice_cell_rs.so");
    let registry = file("REGISTRY_LEAN_SO", "principal_registry_lean.so");
    let e = Elfs {
        lean: read(&lean),
        rust: read(&rust),
        registry: read(&registry),
        voice_bound: step_bound(&lean),
        registry_bound: step_bound(&registry),
    };
    println!("lean voice: {} ({} bytes, stepBound {:?})", lean.display(), e.lean.len(), e.voice_bound);
    println!("rust voice: {} ({} bytes)", rust.display(), e.rust.len());
    println!("lean registry: {} ({} bytes, stepBound {:?})", registry.display(), e.registry.len(), e.registry_bound);
    e
}

fn within(bound: Option<u64>, cu: u64, what: &str) {
    if let Some(b) = bound {
        assert!(cu <= b, "{what}: the Lean program used {cu} compute units, above its stepBound {b}");
    }
}

/// The runtime with the three programs, the registry's root and two principal accounts of zeros,
/// two signers and a payer with lamports, and the Clock at `slot`.
struct World {
    svm: LiteSVM,
    payer: Keypair,
    /// The signers and their principal accounts, in registration order.
    who: [(Keypair, Address); 2],
    /// The words the registry issued them.
    words: [u64; 2],
}

fn world(e: &Elfs, slot: u64) -> World {
    let mut svm = LiteSVM::new();
    for (id, elf, label) in [(REGISTRY, &e.registry, "registry"), (LEAN_VOICE, &e.lean, "lean voice"), (RUST_VOICE, &e.rust, "rust voice")] {
        svm.add_program(id, elf).unwrap_or_else(|err| panic!("{label}: the runtime did not load the ELF: {err:?}"));
    }
    let payer = Keypair::new_from_array([0x12; 32]);
    let a = Keypair::new_from_array([0x11; 32]);
    let b = Keypair::new_from_array([0x13; 32]);
    for k in [&payer, &a, &b] {
        svm.airdrop(&k.pubkey(), SOL).unwrap();
    }
    svm.set_account(ROOT, owned(vec![0; 8], REGISTRY)).unwrap();
    for p in [PA, PB] {
        svm.set_account(p, owned(vec![0; 40], REGISTRY)).unwrap();
    }
    svm.warp_to_slot(slot);
    let clock = svm.get_account(&CLOCK).expect("the Clock sysvar account");
    assert_eq!((clock.data.len(), word(&clock.data, 0)), (40, slot), "the Clock account after warp_to_slot");
    World { svm, payer, who: [(a, PA), (b, PB)], words: [0, 0] }
}

struct Sent {
    result: Result<(), TransactionError>,
    cu: u64,
    logs: Vec<String>,
}

fn send(svm: &mut LiteSVM, payer: &Keypair, ix: Instruction, signers: &[&Keypair]) -> Sent {
    svm.expire_blockhash();
    let mut all = vec![payer];
    all.extend_from_slice(signers);
    let tx = Transaction::new_signed_with_payer(&[ix], Some(&payer.pubkey()), &all, svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(m) => Sent { result: Ok(()), cu: m.compute_units_consumed, logs: m.logs },
        Err(f) => Sent { result: Err(f.err), cu: f.meta.compute_units_consumed, logs: f.meta.logs },
    }
}

fn snapshot(svm: &LiteSVM, keys: &[Address]) -> Vec<Option<Account>> {
    keys.iter().map(|k| svm.get_account(k)).collect()
}

/// `register` signed by signer `i`, naming `root` and the principal account `acct`.
fn register(w: &mut World, i: usize, root: Address, acct: Address) -> Sent {
    let k = &w.who[i].0;
    let ix = Instruction {
        program_id: REGISTRY,
        accounts: vec![AccountMeta::new_readonly(k.pubkey(), true), AccountMeta::new(root, false), AccountMeta::new(acct, false)],
        data: vec![],
    };
    send(&mut w.svm, &w.payer, ix, &[k])
}

/// A world in which both signers registered through the registry's program, in order: each
/// principal account holds its signer's key and the next word, and the root the count. Returns
/// the registrations' compute units.
fn registered(e: &Elfs, slot: u64) -> (World, [u64; 2]) {
    let mut w = world(e, slot);
    let mut cu = [0; 2];
    for i in 0..2 {
        let acct = w.who[i].1;
        let s = register(&mut w, i, ROOT, acct);
        assert_eq!(s.result, Ok(()), "registration {i}; logs:\n{}", s.logs.join("\n"));
        within(e.registry_bound, s.cu, "registration");
        let d = w.svm.get_account(&acct).unwrap().data;
        assert_eq!(&d[..32], &w.who[i].0.pubkey().to_bytes()[..], "registration {i}: the principal account's key");
        assert_eq!((d.len(), word(&d, 32)), (40, i as u64 + 1), "registration {i}: the principal's word");
        let root = w.svm.get_account(&ROOT).unwrap().data;
        assert_eq!((root.len(), word(&root, 0)), (8, i as u64 + 1), "registration {i}: the root's counter");
        w.words[i] = word(&d, 32);
        cu[i] = s.cu;
    }
    (w, cu)
}

#[test]
fn lean_compiled_registry_issues_each_principal_word_once() {
    let e = elfs();
    let (mut w, cu) = registered(&e, 1);
    let mut rows = vec![("register the first signer", "ok".to_string(), cu[0]), ("register the second signer", "ok".to_string(), cu[1])];

    let watch = [ROOT, PA, PB, PC, OTHER_ROOT];
    w.svm.set_account(OTHER_ROOT, owned(vec![0; 8], REGISTRY)).unwrap();
    w.svm.set_account(PC, owned(vec![0; 40], REGISTRY)).unwrap();
    let cases: [(&str, usize, Address, Address, u32); 3] = [
        ("register the first account again", 0, ROOT, PA, 1),
        ("the second signer on the first account", 1, ROOT, PA, 1),
        ("another account as the root", 0, OTHER_ROOT, PC, 6),
    ];
    for (name, i, root, acct, code) in cases {
        let before = snapshot(&w.svm, &watch);
        let s = register(&mut w, i, root, acct);
        assert_eq!(s.result, custom(code), "{name}; logs:\n{}", s.logs.join("\n"));
        assert_eq!(snapshot(&w.svm, &watch), before, "{name}: the registry's accounts changed");
        within(e.registry_bound, s.cu, name);
        rows.push((name, outcome(&s.result), s.cu));
    }

    println!("{:<44} {:<10} {:>8}", "registry case", "result", "lean CU");
    for (name, result, cu) in &rows {
        println!("{name:<44} {result:<10} {cu:>8}");
    }
    if let Some(b) = e.registry_bound {
        println!("registry stepBound {b}: every case at or under it");
    }
}

/// A change to a cell call that breaks one check of `cellPre`, and the code it expects.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Shape {
    Good,
    FiveAccounts,
    Unsigned,
    SignerHasData,
    PrincipalIsSigner,
    PrincipalIsRoot,
    PrincipalOwnedElsewhere,
    PrincipalOfOtherKey,
    CellIsPrincipal,
    LongCell,
    ClockIsCell,
    ClockIsRoot,
    ClockElsewhere,
    ShortCall,
    OtherCaller,
    OtherActor,
    NonzeroFloor,
    LowerCeil,
    SecondSigner,
    OtherEra,
}

const SHAPES: [Shape; 19] = [
    Shape::FiveAccounts,
    Shape::Unsigned,
    Shape::SignerHasData,
    Shape::PrincipalIsSigner,
    Shape::PrincipalIsRoot,
    Shape::PrincipalOwnedElsewhere,
    Shape::PrincipalOfOtherKey,
    Shape::CellIsPrincipal,
    Shape::LongCell,
    Shape::ClockIsCell,
    Shape::ClockIsRoot,
    Shape::ClockElsewhere,
    Shape::ShortCall,
    Shape::OtherCaller,
    Shape::OtherActor,
    Shape::NonzeroFloor,
    Shape::LowerCeil,
    Shape::SecondSigner,
    Shape::OtherEra,
];

impl Shape {
    /// The code of the check of `cellPre` it breaks.
    fn code(self) -> Option<u32> {
        Some(match self {
            Shape::Good => return None,
            Shape::FiveAccounts => 2,
            Shape::Unsigned => 3,
            Shape::SignerHasData => 4,
            Shape::PrincipalIsSigner => 5,
            Shape::PrincipalIsRoot => 6,
            Shape::PrincipalOwnedElsewhere => 7,
            Shape::PrincipalOfOtherKey => 8,
            Shape::CellIsPrincipal => 9,
            Shape::LongCell => 10,
            Shape::ClockIsCell => 11,
            Shape::ClockIsRoot => 12,
            Shape::ClockElsewhere => 13,
            Shape::ShortCall => 14,
            Shape::OtherCaller => 15,
            Shape::OtherActor | Shape::NonzeroFloor | Shape::LowerCeil | Shape::SecondSigner => 16,
            Shape::OtherEra => 17,
        })
    }
}

struct Run {
    sent: Sent,
    /// Every account the instruction names, and the cell.
    keys: Vec<Address>,
    before: Vec<Option<Account>>,
    after: Vec<Option<Account>>,
}

/// Send vector `v`'s call, changed by `shape`, to the voice program `program`, signed by the
/// signer whose principal word is the call's `caller`.
fn call(w: &mut World, program: Address, v: &Vector, shape: Shape) -> Run {
    let i = w.words.iter().position(|&x| x == v.call[1]).unwrap_or_else(|| panic!("[{}] caller {} is not a registered word", v.name, v.call[1]));
    let (principal, other, other_word) = (w.who[i].1, w.who[1 - i].1, w.words[1 - i]);
    let signer = w.who[i].0.pubkey();

    let mut data = bytes(&v.state);
    data.extend(bytes(&[STALE_RESULT]));
    if shape == Shape::LongCell {
        data.extend(bytes(&[0]));
    }
    w.svm.set_account(CELL, owned(data, program)).unwrap();
    if shape == Shape::SignerHasData {
        w.svm.set_account(signer, owned(vec![0; 8], SYSTEM)).unwrap();
    }
    if shape == Shape::PrincipalOwnedElsewhere {
        let d = w.svm.get_account(&principal).unwrap().data;
        w.svm.set_account(COPY, owned(d, SYSTEM)).unwrap();
    }
    if shape == Shape::ClockElsewhere {
        let c = w.svm.get_account(&CLOCK).unwrap();
        w.svm.set_account(OTHER_CLOCK, owned(c.data, c.owner)).unwrap();
    }

    let principal_meta = match shape {
        Shape::PrincipalIsSigner => signer,
        Shape::PrincipalIsRoot => ROOT,
        Shape::PrincipalOwnedElsewhere => COPY,
        Shape::PrincipalOfOtherKey => other,
        _ => principal,
    };
    let cell_meta = if shape == Shape::CellIsPrincipal { principal } else { CELL };
    let clock_meta = match shape {
        Shape::ClockIsCell => CELL,
        Shape::ClockIsRoot => ROOT,
        Shape::ClockElsewhere => OTHER_CLOCK,
        _ => CLOCK,
    };
    let signed = shape != Shape::Unsigned;
    let mut accounts = vec![
        AccountMeta::new_readonly(signer, signed),
        AccountMeta::new_readonly(principal_meta, false),
        AccountMeta::new(cell_meta, false),
        AccountMeta::new_readonly(clock_meta, false),
    ];
    if shape == Shape::FiveAccounts {
        accounts.push(AccountMeta::new_readonly(EXTRA, false));
    }
    let mut keys: Vec<Address> = Vec::new();
    for k in accounts.iter().map(|m| m.pubkey).chain([CELL, principal]) {
        if !keys.contains(&k) {
            keys.push(k);
        }
    }

    let mut words = v.call.clone();
    match shape {
        Shape::ShortCall => words.truncate(14),
        Shape::OtherCaller => words[1] = other_word,
        Shape::OtherActor => words[2] = other_word,
        Shape::NonzeroFloor => words[3] = 1,
        Shape::LowerCeil => words[4] = u64::MAX - 1,
        Shape::OtherEra => words[5] += 1,
        Shape::SecondSigner => words[7] = other_word,
        _ => {}
    }

    let before = snapshot(&w.svm, &keys);
    let ix = Instruction { program_id: program, accounts, data: bytes(&words) };
    let signers: Vec<&Keypair> = if signed { vec![&w.who[i].0] } else { vec![] };
    let sent = send(&mut w.svm, &w.payer, ix, &signers);
    let after = snapshot(&w.svm, &keys);
    Run { sent, keys, before, after }
}

/// What the vector (and the shape) say the run does: on success the cell holds the vector's
/// cells, with its lamports and owner; every other account is unchanged; on failure nothing is.
fn check(v: &Vector, shape: Shape, label: &str, r: &Run) {
    let ctx = || format!("[{label}, {}, {shape:?}] logs:\n{}", v.name, r.sent.logs.join("\n"));
    let expect = match shape.code() {
        Some(c) => Expect::Code(c),
        None => v.program,
    };
    for ((k, b), a) in r.keys.iter().zip(&r.before).zip(&r.after) {
        match (expect, *k == CELL) {
            (Expect::Ok, true) => {
                let (b, a) = (b.as_ref().unwrap(), a.as_ref().unwrap());
                assert_eq!((a.lamports, a.owner), (b.lamports, b.owner), "cell lamports and owner {}", ctx());
                assert_eq!(a.data, bytes(v.cells.as_ref().unwrap()), "cell data {}", ctx());
            }
            _ => assert_eq!(a, b, "account {k} changed {}", ctx()),
        }
    }
    match expect {
        Expect::Ok => assert_eq!(r.sent.result, Ok(()), "{}", ctx()),
        Expect::Code(c) => assert_eq!(r.sent.result, custom(c), "{}", ctx()),
    }
}

#[test]
fn lean_compiled_voice_cell_matches_its_step_and_rust_in_the_runtime() {
    assert_eq!(voice_cell_rs::CLOCK_ADDR, voice_cell_rs::addr_words(&CLOCK.to_bytes()), "the Clock's address words");
    let e = elfs();
    let vec_path = file("VOICE_VECTORS", "voice_cell.vectors");
    let vs = vectors(&String::from_utf8(read(&vec_path)).unwrap());
    println!("vectors: {} ({} cases)", vec_path.display(), vs.len());
    let slot = vs[0].call[5];
    assert!(vs.iter().all(|v| v.call[5] == slot), "every vector's era is one slot");
    for want in [Expect::Ok, Expect::Code(1), Expect::Code(18)] {
        assert!(vs.iter().any(|v| v.program == want), "a vector the program answers with {want:?}");
    }

    let accepted = vs
        .iter()
        .find(|v| v.program == Expect::Ok && v.cells.as_ref().is_some_and(|c| c[9] == 0 && c[..9] != v.state[..] && v.state[0] != 0))
        .expect("a vector with an accepted call on an open cell");
    let runs = vs.iter().map(|v| (v, Shape::Good)).chain(SHAPES.iter().map(|&s| (accepted, s)));

    let mut rows = Vec::new();
    for (v, shape) in runs {
        let (mut w, _) = registered(&e, slot);
        let l = call(&mut w, LEAN_VOICE, v, shape);
        let r = call(&mut w, RUST_VOICE, v, shape);
        check(v, shape, "lean", &l);
        check(v, shape, "rust", &r);
        assert_eq!(l.sent.result, r.sent.result, "[{}, {shape:?}] results differ", v.name);
        let cell = |run: &Run| run.after[run.keys.iter().position(|k| *k == CELL).unwrap()].as_ref().map(|a| a.data.clone());
        assert_eq!(cell(&l), cell(&r), "[{}, {shape:?}] cell data differs", v.name);
        within(e.voice_bound, l.sent.cu, &format!("[{}, {shape:?}]", v.name));
        let name = if shape == Shape::Good { v.name.clone() } else { format!("{} / {shape:?}", v.name) };
        let why = match (&l.sent.result, &v.cells) {
            (Ok(()), Some(c)) if c[9] != 0 => format!(" (refused {})", c[9]),
            _ => String::new(),
        };
        rows.push((name, format!("{}{why}", outcome(&l.sent.result)), l.sent.cu, r.sent.cu));
    }

    println!("{:<48} {:<16} {:>8} {:>8}", "voice case", "result", "lean CU", "rust CU");
    for (name, result, lcu, rcu) in &rows {
        println!("{name:<48} {result:<16} {lcu:>8} {rcu:>8}");
    }
    match e.voice_bound {
        Some(b) => println!("voice stepBound {b}: every case at or under it"),
        None => println!("the voice has no stepBound (its program has a loop)"),
    }
}

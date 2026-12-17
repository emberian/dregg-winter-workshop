//! The Lean-compiled voice cell and its Rust comparator, run in the Solana runtime.
//!
//! `SolanaLift.Compile.Bushel.cellProgram` (solana-lift/lean) translates a cell class's
//! operation table to trjitt's LCNF; `solana-lift-cell voice` compiles the voice class
//! (`PanZk.Bushel.Voice`) with trjitt's `compileToElf` and writes the sBPF v3 ELF and its
//! `stepBound`; `solana-lift-cell vectors voice` writes cases whose expected cells are computed
//! by `Voice.step` itself. This test deploys the ELF and this crate's Rust program in LiteSVM
//! with the mainnet feature set (`LiteSVM::new`) and sends each the same transactions: accounts
//! [authority (signer, no data), cell (writable, owned by the program)], the cell's data the
//! authority's key then the ten cell words, the instruction data the fifteen call words.
//!
//! For every vector it checks that the Lean program's cell is the vector's (success and the ten
//! words byte for byte, the header, the lamports and owner, and the authority's account
//! unchanged), or that the program failed with code 1 and changed nothing when `Voice.step`
//! gives `none`; that the Rust program agrees; that each input check of `cellPre` fails with its
//! own code when its condition is broken; and that the Lean program's compute units are at most
//! the `stepBound` written beside the ELF. Run with `--nocapture` for the table.
//!
//! Files: `VOICE_LEAN_SO`, `VOICE_RS_SO`, `VOICE_VECTORS`, else `artifacts/voice_cell_lean.so`
//! (with `voice_cell_lean.so.stepbound`), `artifacts/voice_cell_rs.so` and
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

const PROGRAM: Address = Address::new_from_array([0xA5; 32]);
const CELL: Address = Address::new_from_array([0x22; 32]);
const EXTRA: Address = Address::new_from_array([0x33; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const SOL: u64 = 1_000_000_000;
/// The result word before the call: the program zeroes it before it runs the class.
const STALE_RESULT: u64 = 0x5a5a_5a5a_5a5a_5a5a;

/// One line of `solana-lift-cell vectors voice`.
struct Vector {
    name: String,
    state: Vec<u64>,
    call: Vec<u64>,
    /// The ten cell words `Voice.step` gives, or `None` when the tag names no operation.
    cells: Option<Vec<u64>>,
}

fn words(field: &str) -> Vec<u64> {
    field.split_whitespace().map(|w| w.parse().unwrap_or_else(|e| panic!("word {w:?}: {e}"))).collect()
}

fn vectors(text: &str) -> Vec<Vector> {
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split(';').collect();
            assert_eq!(f.len(), 4, "vector line {l:?}");
            let v = Vector {
                name: f[0].to_string(),
                state: words(f[1]),
                call: words(f[2]),
                cells: if f[3] == "none" { None } else { Some(words(f[3])) },
            };
            assert_eq!((v.state.len(), v.call.len()), (9, 15), "vector line {l:?}");
            if let Some(c) = &v.cells {
                assert_eq!(c.len(), 10, "vector line {l:?}");
            }
            v
        })
        .collect()
}

fn bytes(ws: &[u64]) -> Vec<u8> {
    ws.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// A change to the transaction that breaks one input check, and the code it expects.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Shape {
    Good,
    /// A third account is passed (code 2).
    ThreeAccounts,
    /// The authority is passed without its signature; another account signs (code 3).
    Unsigned,
    /// The authority's account holds data (code 4).
    AuthorityData,
    /// The authority is passed again as the cell (code 5).
    CellIsAuthority,
    /// The cell holds one word more than the class (code 6).
    LongCell,
    /// The instruction data is one word short (code 7).
    ShortCall,
    /// The cell's header is not the authority's key (code 8).
    ForeignHeader,
}

impl Shape {
    fn code(self) -> Option<u32> {
        match self {
            Shape::Good => None,
            Shape::ThreeAccounts => Some(2),
            Shape::Unsigned => Some(3),
            Shape::AuthorityData => Some(4),
            Shape::CellIsAuthority => Some(5),
            Shape::LongCell => Some(6),
            Shape::ShortCall => Some(7),
            Shape::ForeignHeader => Some(8),
        }
    }
}

struct Run {
    result: Result<(), TransactionError>,
    cu: u64,
    cell_before: Account,
    cell: Account,
    authority_before: Account,
    authority: Account,
    logs: Vec<String>,
}

fn run(elf: &[u8], label: &str, v: &Vector, shape: Shape) -> Run {
    let mut svm = LiteSVM::new();
    svm.add_program(PROGRAM, elf)
        .unwrap_or_else(|e| panic!("{label}: the runtime did not load the ELF: {e:?}"));
    let authority = Keypair::new_from_array([0x11; 32]);
    let payer = Keypair::new_from_array([0x12; 32]);
    svm.airdrop(&authority.pubkey(), SOL).unwrap();
    svm.airdrop(&payer.pubkey(), SOL).unwrap();
    if shape == Shape::AuthorityData {
        let a = Account { lamports: SOL, data: vec![0; 8], owner: SYSTEM, executable: false, rent_epoch: 0 };
        svm.set_account(authority.pubkey(), a).unwrap();
    }

    let mut header = authority.pubkey().to_bytes();
    if shape == Shape::ForeignHeader {
        header[31] ^= 1;
    }
    let mut data = header.to_vec();
    data.extend(bytes(&v.state));
    data.extend(bytes(&[STALE_RESULT]));
    if shape == Shape::LongCell {
        data.extend(bytes(&[0]));
    }
    let cell_before = Account { lamports: SOL, data, owner: PROGRAM, executable: false, rent_epoch: 0 };
    svm.set_account(CELL, cell_before.clone()).unwrap();
    let authority_before = svm.get_account(&authority.pubkey()).unwrap();

    let signed = shape != Shape::Unsigned;
    let cell = if shape == Shape::CellIsAuthority { authority.pubkey() } else { CELL };
    let mut accounts = vec![AccountMeta::new_readonly(authority.pubkey(), signed), AccountMeta::new(cell, false)];
    if shape == Shape::ThreeAccounts {
        accounts.push(AccountMeta::new_readonly(EXTRA, false));
    }
    let call = if shape == Shape::ShortCall { &v.call[..14] } else { &v.call[..] };
    let ix = Instruction { program_id: PROGRAM, accounts, data: bytes(call) };
    let signers: Vec<&Keypair> = if signed { vec![&payer, &authority] } else { vec![&payer] };
    let tx = Transaction::new_signed_with_payer(&[ix], Some(&payer.pubkey()), &signers, svm.latest_blockhash());
    let (result, meta) = match svm.send_transaction(tx) {
        Ok(meta) => (Ok(()), meta),
        Err(failed) => (Err(failed.err), failed.meta),
    };
    Run {
        result,
        cu: meta.compute_units_consumed,
        cell_before,
        cell: svm.get_account(&CELL).unwrap(),
        authority_before,
        authority: svm.get_account(&authority.pubkey()).unwrap(),
        logs: meta.logs,
    }
}

fn custom(code: u32) -> Result<(), TransactionError> {
    Err(TransactionError::InstructionError(0, InstructionError::Custom(code)))
}

/// What the vector (and the shape) say the run does.
fn check(v: &Vector, shape: Shape, label: &str, r: &Run) {
    let ctx = || format!("[{label}, {}, {shape:?}] logs:\n{}", v.name, r.logs.join("\n"));
    assert_eq!((r.cell.lamports, r.cell.owner), (r.cell_before.lamports, r.cell_before.owner), "{}", ctx());
    assert_eq!(r.authority, r.authority_before, "authority account {}", ctx());
    match (shape.code(), &v.cells) {
        (None, Some(cells)) => {
            assert_eq!(r.result, Ok(()), "{}", ctx());
            let mut want = r.cell_before.data[..32].to_vec();
            want.extend(bytes(cells));
            assert_eq!(r.cell.data, want, "cell data {}", ctx());
        }
        (code, _) => {
            assert_eq!(r.result, custom(code.unwrap_or(1)), "{}", ctx());
            assert_eq!(r.cell.data, r.cell_before.data, "cell data {}", ctx());
        }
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

fn outcome(r: &Result<(), TransactionError>) -> String {
    match r {
        Ok(()) => "ok".to_string(),
        Err(TransactionError::InstructionError(_, InstructionError::Custom(c))) => format!("code {c}"),
        Err(e) => format!("{e:?}"),
    }
}

#[test]
fn lean_compiled_voice_cell_matches_its_step_and_rust_in_the_runtime() {
    let lean_path = file("VOICE_LEAN_SO", "voice_cell_lean.so");
    let rs_path = file("VOICE_RS_SO", "voice_cell_rs.so");
    let vec_path = file("VOICE_VECTORS", "voice_cell.vectors");
    let (lean, rs) = (read(&lean_path), read(&rs_path));
    let bound_path = PathBuf::from(format!("{}.stepbound", lean_path.display()));
    let bound_text = String::from_utf8(read(&bound_path)).unwrap();
    let bound: Option<u64> = match bound_text.trim() {
        "none" => None,
        s => Some(s.parse().unwrap_or_else(|e| panic!("{}: {s:?}: {e}", bound_path.display()))),
    };
    let vs = vectors(&String::from_utf8(read(&vec_path)).unwrap());
    println!("lean: {} ({} bytes)", lean_path.display(), lean.len());
    println!("rust: {} ({} bytes)", rs_path.display(), rs.len());
    println!("vectors: {} ({} cases)", vec_path.display(), vs.len());
    assert!(vs.iter().any(|v| v.cells.is_none()) && vs.iter().any(|v| v.cells.is_some()));

    let accepted = vs
        .iter()
        .find(|v| v.cells.as_ref().is_some_and(|c| c[9] == 0 && c[..9] != v.state[..]))
        .expect("a vector with an accepted call");
    let shapes = [
        Shape::ThreeAccounts,
        Shape::Unsigned,
        Shape::AuthorityData,
        Shape::CellIsAuthority,
        Shape::LongCell,
        Shape::ShortCall,
        Shape::ForeignHeader,
    ];
    let runs = vs.iter().map(|v| (v, Shape::Good)).chain(shapes.iter().map(|&s| (accepted, s)));

    let mut rows = Vec::new();
    for (v, shape) in runs {
        let l = run(&lean, "lean", v, shape);
        let r = run(&rs, "rust", v, shape);
        check(v, shape, "lean", &l);
        check(v, shape, "rust", &r);
        assert_eq!(l.result, r.result, "[{}, {shape:?}] results differ", v.name);
        assert_eq!(l.cell.data, r.cell.data, "[{}, {shape:?}] cell data differs", v.name);
        if let Some(b) = bound {
            assert!(l.cu <= b, "[{}, {shape:?}] Lean program used {} compute units, above its stepBound {b}", v.name, l.cu);
        }
        let name = if shape == Shape::Good { v.name.clone() } else { format!("{} / {shape:?}", v.name) };
        let why = match (&l.result, &v.cells) {
            (Ok(()), Some(c)) if c[9] != 0 => format!(" (refused {})", c[9]),
            _ => String::new(),
        };
        rows.push((name, format!("{}{why}", outcome(&l.result)), l.cu, r.cu));
    }

    println!("{:<44} {:<16} {:>8} {:>8}", "case", "result", "lean CU", "rust CU");
    for (name, result, lcu, rcu) in &rows {
        println!("{name:<44} {result:<16} {lcu:>8} {rcu:>8}");
    }
    match bound {
        Some(b) => println!("Lean stepBound {b}: every case at or under it"),
        None => println!("{}: no stepBound (the program has a loop)", bound_path.display()),
    }
}

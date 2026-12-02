//! Linear Horn clauses (`lean/Dsig/Horn/Linear.lean`, `LinearSound.lean`) and the heap machine on
//! them (`Heap.lean`, `HeapDescriptor.lean`) end to end through [`dsig_certs::linear`], on the
//! descriptors `lean/scripts/LinearFixtures.lean` writes.
//!
//! The Lean theorems: `Dsig.Horn.Linear.linearDescriptor_sound` (a satisfying assignment names a
//! run) and `Dsig.Horn.Heap.heapDescriptor_sound` (for the heap program, a memory-safe machine run).
//!
//! The tests that prove (`*_prove*`, `*_rejected*`, `cycle_balances_*`) belong on a build box
//! (`--release`, `-C target-cpu=native`). The others are cheap.

use dsig_certs::datalog::Fact;
use dsig_certs::linear::{
    Firing, HeapCertificate, Instr, LinearCircuit, LinearProgram, LinearVerifyError, Mach, PROTOCOL, Row, assemble,
    compile_descriptor, enc, heap_run, prog_edb, prove_witness, public_columns, replay,
};
use dsig_certs::pinned::load_user;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PublicInputs, Witness, verify_zk_closed};
use std::time::Instant;

fn rng() -> XofRng {
    XofRng::from_seed([7; 32])
}

/// `Dsig.Horn.Heap.safeProg`, `safeStart`, `safeEnd`.
fn safe() -> (Vec<Instr>, Mach, Mach) {
    (
        vec![Instr::Alloc(0), Instr::Store(0, 1), Instr::Load(2, 0), Instr::Free(0), Instr::Halt],
        Mach { pc: 0, regs: vec![0, 7, 0], heap: vec![None, None] },
        Mach { pc: 4, regs: vec![0, 7, 7], heap: vec![None, None] },
    )
}

/// `Dsig.Horn.Heap.uafProg`, `uafStart`: allocate, free, load from the freed cell, halt.
fn uaf() -> (Vec<Instr>, Mach) {
    (vec![Instr::Alloc(0), Instr::Free(0), Instr::Load(1, 0), Instr::Halt], Mach { pc: 0, regs: vec![0, 0], heap: vec![None] })
}

fn assert_proof_rejected(r: Result<(), LinearVerifyError>, what: &str) {
    match r {
        Err(LinearVerifyError::Proof(_)) => {}
        Err(LinearVerifyError::Instance(e)) => panic!("{what}: rejected as an instance ({e}), not by the proof"),
        Ok(()) => panic!("{what}: accepted"),
    }
}

/// The Rust statement for the fixture equals the facts Lean computes (`progEdb`, `enc`).
#[test]
fn heap_statement_matches_lean_encoding() {
    let kat = include_str!("kat/horn_linear_heap_safe.facts");
    let (mut edb, mut init, mut fin) = (vec![], vec![], vec![]);
    for line in kat.lines() {
        let w: Vec<&str> = line.split_whitespace().collect();
        let f = Fact { rel: w[1].parse().unwrap(), args: w[2..].iter().map(|x| x.parse().unwrap()).collect() };
        match w[0] {
            "edb" => edb.push(f),
            "init" => init.push(f),
            "final" => fin.push(f),
            k => panic!("unknown line {k}"),
        }
    }
    let (prog, start, end) = safe();
    assert_eq!(HeapCertificate::statement(&prog, &start, &end), (edb, init, fin));
}

/// The machine runs the fixture to `safeEnd`, and the run replays as multiset rewriting.
#[test]
fn heap_run_reaches_safe_end_and_replays() {
    let (prog, start, end) = safe();
    let (firings, reached) = heap_run(&prog, &start, 8).unwrap();
    assert_eq!(reached, end);
    let c = HeapCertificate::fixture();
    let (edb, init, fin) = HeapCertificate::statement(&prog, &start, &end);
    replay(c.circuit().program(), &edb, &init, &fin, &firings).expect("the run replays");
}

/// The machine stops at the load from a freed cell, and the replay refuses to fire the load: the
/// freed cell's `pt` fact was consumed by `free`.
#[test]
fn use_after_free_has_no_run() {
    let (prog, start) = uaf();
    let e = heap_run(&prog, &start, 8).unwrap_err();
    assert_eq!(e, "pc 2: cell 0 is free");
    let c = HeapCertificate::fixture();
    let p = c.circuit().program();
    let firings = vec![
        Firing { rule: 0, env: vec![0, 1, 0, 0, 0, 0, 0] },
        Firing { rule: 1, env: vec![1, 2, 0, 0, 0, 0, 0] },
        Firing { rule: 2, env: vec![2, 3, 1, 0, 0, 0, 0] },
    ];
    let halted = Mach { pc: 3, regs: vec![0, 0], heap: vec![Some(0)] };
    let (edb, init, fin) = HeapCertificate::statement(&prog, &start, &halted);
    let e = replay(p, &edb, &init, &fin, &firings).unwrap_err();
    assert!(e.starts_with("step 2: no live"), "{e}");
}

#[test]
fn heap_safe_program_proves_and_verifies() {
    let c = HeapCertificate::fixture();
    let (prog, start, end) = safe();
    let t = Instant::now();
    let (reached, proof) = c.prove(&prog, &start, &mut rng()).unwrap();
    let tp = t.elapsed();
    assert_eq!(reached, end);
    let t = Instant::now();
    c.verify(&prog, &start, &end, &proof).expect("honest proof verifies");
    let tv = t.elapsed();
    let bytes = proof.to_bytes().len();
    eprintln!("horn_linear_heap: steps=4 prove={tp:?} verify={tv:?} proof_bytes={bytes}");
}

/// `store r r` and `load r r` go through `storeSelfRule` and `loadSelfRule`: the address
/// register's one fact is consumed once. The first cell is allocated and never freed, which the
/// end state lists.
fn aliased() -> (Vec<Instr>, Mach, Mach) {
    (
        vec![Instr::Alloc(0), Instr::Alloc(0), Instr::Store(0, 0), Instr::Load(0, 0), Instr::Halt],
        Mach { pc: 0, regs: vec![5], heap: vec![None, None, None] },
        Mach { pc: 4, regs: vec![1], heap: vec![Some(0), Some(1), None] },
    )
}

#[test]
fn heap_run_aliased_operands_replay() {
    let (prog, start, end) = aliased();
    let (firings, reached) = heap_run(&prog, &start, 8).unwrap();
    assert_eq!(reached, end);
    assert_eq!(firings.iter().map(|f| f.rule).collect::<Vec<_>>(), vec![0, 0, 6, 5]);
    let c = HeapCertificate::fixture();
    let (edb, init, fin) = HeapCertificate::statement(&prog, &start, &end);
    replay(c.circuit().program(), &edb, &init, &fin, &firings).expect("the run replays");
}

#[test]
fn heap_aliased_operands_prove_and_verify() {
    let c = HeapCertificate::fixture();
    let (prog, start, end) = aliased();
    let (reached, proof) = c.prove(&prog, &start, &mut rng()).unwrap();
    assert_eq!(reached, end);
    c.verify(&prog, &start, &end, &proof).expect("honest proof verifies");
}

/// An honest proof checked against end states the run does not reach.
#[test]
fn heap_proof_for_other_end_state_is_rejected() {
    let c = HeapCertificate::fixture();
    let (prog, start, end) = safe();
    let (_, proof) = c.prove(&prog, &start, &mut rng()).unwrap();
    let wrong_value = Mach { regs: vec![0, 7, 8], ..end.clone() };
    assert_proof_rejected(c.verify(&prog, &start, &wrong_value, &proof), "a different loaded value");
    let leaked = Mach { heap: vec![Some(7), None], ..end.clone() };
    assert_proof_rejected(c.verify(&prog, &start, &leaked, &proof), "the cell still allocated");
    let other_prog = vec![Instr::Alloc(0), Instr::Store(0, 1), Instr::Load(2, 0), Instr::Halt, Instr::Halt];
    assert_proof_rejected(c.verify(&other_prog, &start, &end, &proof), "a program without the free");
}

/// The use-after-free run laid out anyway: the load consumes the `pt(0, 0)` token `free` already
/// consumed (birth 1), and the claimed end is the halt. The bus sees the token popped twice.
#[test]
fn use_after_free_rows_reusing_a_freed_token_are_rejected() {
    let c = HeapCertificate::fixture();
    let (prog, start) = uaf();
    let rows = vec![
        // alloc 0: pc(0), free(0), reg(0, 0), all initial
        Row { firing: Firing { rule: 0, env: vec![0, 1, 0, 0, 0, 0, 0] }, births: vec![0, 0, 0] },
        // free 0: pc(1), reg(0, 0), pt(0, 0) from step 0
        Row { firing: Firing { rule: 1, env: vec![1, 2, 0, 0, 0, 0, 0] }, births: vec![1, 1, 1] },
        // load 1 0: pc(2) from step 1, reg(1, 0) initial, reg(0, 0) from step 1, pt(0, 0) again
        Row { firing: Firing { rule: 2, env: vec![2, 3, 1, 0, 0, 0, 0] }, births: vec![2, 0, 2, 1] },
    ];
    // what is left if the second pop of pt(0, 0) went through: pc(3), reg(0, 0), reg(1, 0),
    // pt(0, 0) (made by the load), free(0) (made by free)
    let halted = Mach { pc: 3, regs: vec![0, 0], heap: vec![Some(0)] };
    let (edb, init, mut fin) = HeapCertificate::statement(&prog, &start, &halted);
    fin.push(Fact { rel: 4, args: vec![0; 5] });
    let fin_births = vec![3, 3, 3, 3, 2];
    let w = c.circuit().witness_from_rows(&edb, &init, &fin, &rows, &fin_births).unwrap();
    let proof = prove_witness(&w, &mut rng()).unwrap();
    assert_proof_rejected(c.circuit().verify(&edb, &init, &fin, &proof), "a freed cell's token consumed twice");
}

fn cycle() -> LinearCircuit {
    const PIN: &str = "ecb243a535ad4f76085e65e6a10ea6922e20d986a0ce7c03940e247adebd1408";
    let pins = include_str!("kat/horn_linear_cycle.pins");
    assert!(pins.starts_with(PIN));
    LinearCircuit::load(
        include_bytes!("kat/horn_linear_cycle.dsig.cbor"),
        include_str!("kat/horn_linear_cycle.lprog"),
        pins,
    )
    .unwrap()
}

const WEAK_PIN: &str = "f8babc4923e47febba1df1152593d9667afd0444750c80527293d6aa900055d8";
const WEAK_CBOR: &[u8] = include_bytes!("kat/horn_linear_cycle_without_births.dsig.cbor");
const WEAK_PINS: &str = include_str!("kat/horn_linear_cycle_without_births.pins");

/// The Rust compiler of the descriptor reproduces Lean's bytes for every fixture, and the loader
/// refuses the cycle descriptor without birth bounds even though its manifest (and manifest pin)
/// are the real one's.
#[test]
fn rust_recompilation_matches_lean_and_refuses_the_weakened_descriptor() {
    assert!(WEAK_PINS.starts_with(WEAK_PIN));
    const HEAP_PIN: &str = "30a47ebd015cdbcaba51d0d26b77df361312661d6584bbcc9dd2c9240237861c";
    let heap_cbor: &[u8] = include_bytes!("kat/horn_linear_heap.dsig.cbor");
    const CYCLE_PIN: &str = "ecb243a535ad4f76085e65e6a10ea6922e20d986a0ce7c03940e247adebd1408";
    let cycle_cbor: &[u8] = include_bytes!("kat/horn_linear_cycle.dsig.cbor");
    for (cbor, manifest, pin_hex) in [
        (heap_cbor, include_str!("kat/horn_linear_heap.lprog"), HEAP_PIN),
        (cycle_cbor, include_str!("kat/horn_linear_cycle.lprog"), CYCLE_PIN),
    ] {
        let p = LinearProgram::from_manifest(manifest).unwrap();
        let (bytes, pin) = compile_descriptor(&p).unwrap();
        assert_eq!(bytes, cbor, "Rust and Lean compile the same bytes");
        let got_hex: String = pin.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(got_hex, pin_hex);
    }
    let e = LinearCircuit::load(WEAK_CBOR, include_str!("kat/horn_linear_cycle_without_births.lprog"), WEAK_PINS)
        .err()
        .expect("the weakened descriptor is refused");
    assert_eq!(e, "the descriptor is not the compilation of the manifest's program");
}

/// `a ⊸ b` then `b ⊸ a, c` from the empty state to `c`: step 0 consumes the `a` step 1 makes
/// (birth 2). Pushes and pops balance, so the descriptor without birth bounds accepts (driven
/// here through `dsig_piop` directly, since [`LinearCircuit::load`] refuses it); the real one
/// rejects (the `born0` bound fails at step 0). `Dsig.Horn.Linear.balance_without_births_admits_cycle`
/// is the same counterexample in Lean.
#[test]
fn cycle_balances_without_births_and_is_rejected_with_them() {
    let real = cycle();
    let p = real.program().clone();
    let c_fact = Fact { rel: 3, args: vec![0] };
    let fin = vec![c_fact.clone()];
    let firings = vec![Firing { rule: 0, env: vec![] }, Firing { rule: 1, env: vec![] }];
    assert!(replay(&p, &[], &[], &fin, &firings).is_err(), "no run exists");
    let rows = vec![Row { firing: firings[0].clone(), births: vec![2] }, Row { firing: firings[1].clone(), births: vec![1] }];

    let dpin: [u8; 32] = core::array::from_fn(|i| u8::from_str_radix(&WEAK_PINS[2 * i..2 * i + 2], 16).unwrap());
    let weak = load_user(WEAK_CBOR, &dpin).unwrap();
    let public = public_columns(&p, &[], &[], &fin).unwrap();
    let wit = assemble(&p, &[], &rows, &[2]).unwrap();
    let mut w = Witness::new(&weak);
    for (t, c, v) in public.iter().chain(&wit) {
        w.set(t, c, v.iter().map(|&x| Fp::new(x)).collect()).unwrap();
    }
    let proof = prove_witness(&w, &mut rng()).unwrap();
    let mut pi = PublicInputs::new(&weak);
    for (t, c, v) in &public {
        pi.set(t, c, v.iter().map(|&x| Fp::new(x)).collect()).unwrap();
    }
    verify_zk_closed(&pi, &proof, &mut Transcript::new(PROTOCOL)).expect("balance alone accepts the cycle");

    let proof = prove_witness(&real.witness_from_rows(&[], &[], &fin, &rows, &[2]).unwrap(), &mut rng()).unwrap();
    assert_proof_rejected(real.verify(&[], &[], &fin, &proof), "the descriptor with births");
}

/// The cycle's encodings: the program text the circuit has is the one in the manifest.
#[test]
fn cycle_manifest_is_the_lean_program() {
    let p = cycle().program().clone();
    assert_eq!(p.rules.len(), 2);
    assert_eq!((p.rules[0].cons.len(), p.rules[0].prod.len()), (1, 1));
    assert_eq!((p.rules[1].cons.len(), p.rules[1].prod.len()), (1, 2));
    assert_eq!(prog_edb(&[Instr::Halt]), vec![Fact { rel: 5, args: vec![0, 6, 0, 0, 0] }]);
    assert_eq!(enc(&Mach { pc: 1, regs: vec![], heap: vec![] }), vec![Fact { rel: 1, args: vec![1, 0, 0, 0, 0] }]);
}

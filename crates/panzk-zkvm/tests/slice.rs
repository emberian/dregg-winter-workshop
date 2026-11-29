//! The slice proves and verifies any well-formed message, rejects each tampering, and for each
//! tampering a named weakening of the verifier accepts it.

use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::program::*;
use panzk_zkvm::{Checks, Message, SliceError, Statement, System, le_words};

const BASE: u64 = 4096;

fn payload() -> [u8; 32] {
    core::array::from_fn(|i| (7 * i + 3) as u8)
}

fn setup() -> (System, Statement, Message) {
    let system = System::embedded().expect("artifacts");
    let msg = Message::well_formed(payload());
    (system, Statement { base: BASE, digest: sha256(&msg.payload) }, msg)
}

fn rejected_by(result: Result<(), SliceError>) -> &'static str {
    match result {
        Err(SliceError::Rejected { coprocessor, .. }) => coprocessor,
        Err(SliceError::Opening(_)) => "opening",
        other => panic!("expected a rejection, got {other:?}"),
    }
}

/// The wires the gate table computes in Rust are the wires the Lean emitter computed for the
/// same run, on every gate: the Rust witness generator and `evalGates` agree.
#[test]
fn the_generated_wires_are_the_emitters() {
    let (system, stmt, msg) = setup();
    let columns = System::embedded_columns().unwrap();
    let trace = system.trace(&msg).unwrap();
    let wires = system.wires(&system.input_words(&stmt, &trace));
    assert_eq!(wires.len(), columns.gates);
    let emitted: Vec<bool> = columns.columns[1][..columns.gates].iter().map(|&v| v == 1).collect();
    assert_eq!(wires, emitted);
}

/// The tables of `program.rs` describe the program: on an honest run, every request variable
/// ends as the address of its event's cell and every response variable starts as the value
/// its cycle reads.
#[test]
fn the_schedule_matches_the_program() {
    let (system, stmt, msg) = setup();
    let trace = system.trace(&msg).unwrap();
    let input = system.input_words(&stmt, &trace);
    let output = system.output_words(&system.wires(&input));
    let digest = le_words(&stmt.digest);
    assert_eq!(input[VAR_BASE], BASE);
    assert_eq!(input[VAR_DIGEST..VAR_DIGEST + 4], digest);
    assert_eq!((output[VAR_RESULT], output[WORD_OK], output[WORD_CLOCK]), (0, 1, 0));
    for (cycle, event) in SCHEDULE.iter().enumerate() {
        match *event {
            Event::Load { request, cell } | Event::CallRead { request, cell } | Event::CallWrite { request, cell, .. } => {
                assert_eq!(output[request], BASE + 8 * cell as u64, "request of cycle {cycle}");
            }
            // An idle cycle reads the last cell, which nothing writes, so no response variable
            // can be matched to an idle cycle by accident.
            Event::Idle => assert_eq!(trace.rv[cycle], 0),
            Event::Input(_) => {}
        }
    }
    assert_eq!(trace.rv[CALL_READS..CALL_READS + 4], le_words(&msg.payload));
    assert_eq!(trace.wv[CALL_WRITES..CALL_WRITES + 4], digest);
}

#[test]
fn an_honest_run_is_accepted() {
    let (system, stmt, msg) = setup();
    let proof = system.prove(&stmt, &msg, [1; 32]).unwrap();
    system.verify(&stmt, &proof).unwrap();
}

/// Not one fixed input: a random payload at another base proves and verifies.
#[test]
fn any_payload_is_accepted() {
    let system = System::embedded().unwrap();
    let mut rng = XofRng::from_seed([11; 32]);
    let mut payload = [0u8; 32];
    rng.fill(&mut payload);
    let msg = Message::well_formed(payload);
    let stmt = Statement { base: 1 << 20, digest: sha256(&payload) };
    let proof = system.prove(&stmt, &msg, [8; 32]).unwrap();
    system.verify(&stmt, &proof).unwrap();
}

/// A verifier with another digest, or another base, rejects an honest proof.
#[test]
fn a_different_statement_is_rejected() {
    let (system, stmt, msg) = setup();
    let proof = system.prove(&stmt, &msg, [2; 32]).unwrap();
    let mut other = stmt;
    other.digest[5] ^= 1;
    assert!(system.verify(&other, &proof).is_err());
    let mut other = stmt;
    other.base += 128;
    assert!(system.verify(&other, &proof).is_err());
    // A base that is not cell-aligned is not a statement at all: its low bits would be confused
    // with the cell index of a request.
    let mut other = stmt;
    other.base += 8;
    assert_eq!(rejected_by(system.verify(&other, &proof)), "statement");
}

/// The prover has no run for a message that is not well formed, and none for a digest that is
/// not the payload's.
#[test]
fn the_prover_refuses_runs_that_do_not_fit() {
    let (system, stmt, msg) = setup();
    let wrong_magic = Message { magic: MAGIC ^ 1, ..msg };
    assert!(matches!(system.prove(&stmt, &wrong_magic, [3; 32]), Err(SliceError::WitnessMismatch(_))));
    let mut other_payload = msg;
    other_payload.payload[0] ^= 1;
    assert!(matches!(system.prove(&stmt, &other_payload, [3; 32]), Err(SliceError::WitnessMismatch(_))));
}

/// Tooth: a message with the wrong magic, proved with the program's wires of the honest message.
/// The memory holds the forged magic; only the wiring of that response variable to its cycle
/// sees the difference.
#[test]
fn tooth_wrong_magic() {
    let (system, stmt, msg) = setup();
    let forged = Message { magic: MAGIC ^ (1 << 40), ..msg };
    let honest_wires = system.wires(&system.input_words(&stmt, &system.trace(&msg).unwrap()));
    let words = system.table_from(&forged, &system.trace(&forged).unwrap(), &honest_wires).unwrap();
    let checks = system.checks(&stmt);
    let proof = system.prove_table(&stmt, &forged, words.clone(), &checks, [4; 32]).unwrap();
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "wiring");

    // The checker without those 64 copy constraints accepts.
    let response = (0..IO_WORDS).find(|&w| input_role(w) == Input::Response(6)).unwrap();
    let full = checks.wiring.equal.len();
    let mut weak = checks.clone();
    let row = system.wiring_input_position(response);
    weak.wiring.equal.retain(|&(p, _)| !(row..row + 64).contains(&p));
    assert_eq!(weak.wiring.equal.len(), full - 64);
    let proof = system.prove_table(&stmt, &forged, words, &weak, [4; 32]).unwrap();
    system.verify_with(&stmt, &proof, &weak).unwrap();
}

/// Tooth: the program's run on a wrong magic, with its result wires overwritten to claim `0`.
/// Every copy and constant holds; the gates that compute the result do not.
#[test]
fn tooth_forged_result() {
    let (system, stmt, msg) = setup();
    let forged = Message { magic: MAGIC ^ 1, ..msg };
    let trace = system.trace(&forged).unwrap();
    let mut wires = system.wires(&system.input_words(&stmt, &trace));
    assert_ne!(system.output_words(&wires)[VAR_RESULT], 0);
    let first = system.gates() - 64 * IO_WORDS + 64 * VAR_RESULT;
    wires[first..first + 64].iter_mut().for_each(|b| *b = false);
    let words = system.table_from(&forged, &trace, &wires).unwrap();
    let checks = system.checks(&stmt);
    assert!(system.wiring_holds(&checks, &words));
    let proof = system.prove_table(&stmt, &forged, words.clone(), &checks, [9; 32]).unwrap();
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "prog");

    // The checker without the gate rows accepts a wrong magic.
    let weak = Checks { prog: false, ..checks };
    let proof = system.prove_table(&stmt, &forged, words, &weak, [9; 32]).unwrap();
    system.verify_with(&stmt, &proof, &weak).unwrap();
}

/// Tooth: a payload that does not hash to the public digest. The compression is of the real
/// payload, so the call writes the real digest; the forged trace then has the program's four
/// loads return the public digest instead of what was written.
#[test]
fn tooth_stale_digest_reads() {
    let (system, stmt, msg) = setup();
    let mut forged = msg;
    forged.payload[9] ^= 0x20;
    assert_ne!(sha256(&forged.payload), stmt.digest);
    let mut trace = system.trace(&forged).unwrap();
    let claimed = le_words(&stmt.digest);
    // Cycles 16..20 load the digest buffer: forge what they read, and keep them read-only.
    // Their increments are the honest ones for writing that value over the real digest, so the
    // read value is the only thing in the trace that is false.
    let real = le_words(&sha256(&forged.payload));
    trace.rv[16..20].copy_from_slice(&claimed);
    trace.wv[16..20].copy_from_slice(&claimed);
    for i in 0..4 {
        trace.inc[16 + i] = claimed[i] ^ real[i];
    }
    let wires = system.wires(&system.input_words(&stmt, &trace));
    let words = system.table_from(&forged, &trace, &wires).unwrap();
    let checks = system.checks(&stmt);
    // Every copy and constant constraint holds: the forgery is in the memory alone.
    assert!(system.wiring_holds(&checks, &words));
    let proof = system.prove_table(&stmt, &forged, words.clone(), &checks, [5; 32]).unwrap();
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "ram");

    // The checker without the memory argument accepts a digest of nothing.
    let weak = Checks { ram: false, ..checks };
    let proof = system.prove_table(&stmt, &forged, words, &weak, [5; 32]).unwrap();
    system.verify_with(&stmt, &proof, &weak).unwrap();
}

/// Tooth: the call hashes something other than the payload in memory. Without the wiring of the
/// message schedule to the call's reads, the compression is of an unrelated block.
#[test]
fn tooth_call_hashes_another_block() {
    let (system, stmt, msg) = setup();
    // Memory holds a different payload; the compression (and so the digest) is of the original.
    let mut forged = msg;
    forged.payload[31] ^= 0x80;
    let mut trace = system.trace(&forged).unwrap();
    let digest = le_words(&stmt.digest);
    trace.wv[CALL_WRITES..CALL_WRITES + 4].copy_from_slice(&digest);
    trace.inc[CALL_WRITES..CALL_WRITES + 4].copy_from_slice(&digest);
    trace.rv[16..20].copy_from_slice(&digest);
    trace.wv[16..20].copy_from_slice(&digest);
    let wires = system.wires(&system.input_words(&stmt, &trace));
    let words = system.table_from(&msg, &trace, &wires).unwrap();
    let checks = system.checks(&stmt);
    let proof = system.prove_table(&stmt, &msg, words.clone(), &checks, [6; 32]).unwrap();
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "wiring");

    let mut weak = checks.clone();
    let schedule = system.wiring_schedule_positions();
    weak.wiring.equal.retain(|(p, _)| !schedule.contains(p));
    assert_eq!(weak.wiring.equal.len(), checks.wiring.equal.len() - 256);
    let proof = system.prove_table(&stmt, &msg, words, &weak, [6; 32]).unwrap();
    system.verify_with(&stmt, &proof, &weak).unwrap();
}

/// Tooth: a flipped coefficient of the opening.
#[test]
fn tooth_tampered_opening() {
    let (system, stmt, msg) = setup();
    let mut proof = system.prove(&stmt, &msg, [7; 32]).unwrap();
    proof.opening.pcs.final_coeffs[3] ^= dsig_binfield::BinExt::ONE;
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "opening");
}

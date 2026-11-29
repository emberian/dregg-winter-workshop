//! The slice proves, verifies, and rejects each tampering; for each tampering a named weakening
//! of the verifier accepts it.

use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::program::*;
use panzk_zkvm::{Checks, Columns, Message, SliceError, Statement, System, le_words};

const BASE: u64 = 4096;

fn payload() -> [u8; 32] {
    core::array::from_fn(|i| (7 * i + 3) as u8)
}

fn setup() -> (System, Columns, Statement, Message) {
    let system = System::embedded().expect("artifacts");
    let columns = System::embedded_columns().unwrap();
    let msg = Message::well_formed(payload());
    (system, columns, Statement { base: BASE, digest: sha256(&msg.payload) }, msg)
}

fn word(bits: &[u64]) -> u64 {
    bits.iter().enumerate().fold(0, |acc, (i, b)| acc | (b << i))
}

/// The tables of `program.rs` describe the emitted program: on the emitter's run, every request
/// variable ends as the address of its event's cell and every response variable starts as the
/// value its cycle reads.
#[test]
fn the_schedule_matches_the_emitted_program() {
    let (system, columns, stmt, msg) = setup();
    let io = &columns.columns[0];
    let input = |w: usize| word(&io[64 * w..64 * w + 64]);
    let first = columns.gates - columns.outputs;
    let output = |w: usize| word(&io[first + 64 * w..first + 64 * w + 64]);
    let trace = system.trace(&msg).unwrap();
    let digest = le_words(&stmt.digest);
    for w in 0..IO_WORDS {
        match input_role(w) {
            Input::Base => assert_eq!(input(w), BASE),
            Input::Digest(i) => assert_eq!(input(w), digest[i]),
            Input::Zero => assert_eq!(input(w), 0),
            Input::Ok => assert_eq!(input(w), 1),
            Input::Response(cycle) => assert_eq!(input(w), trace.rv[cycle], "response of cycle {cycle}"),
        }
    }
    assert_eq!((output(VAR_RESULT), output(WORD_OK), output(WORD_CLOCK)), (0, 1, 0));
    for (cycle, event) in SCHEDULE.iter().enumerate() {
        match *event {
            Event::Load { request, cell } | Event::CallRead { request, cell } | Event::CallWrite { request, cell, .. } => {
                assert_eq!(output(request), BASE + 8 * cell as u64, "request of cycle {cycle}");
            }
            // An idle cycle reads the last cell, which nothing writes, so no response variable
            // can be matched to an idle cycle by accident.
            Event::Idle => assert_eq!(trace.rv[cycle], 0),
            Event::Input(_) => {}
        }
    }
    // The call's cycles read the payload and write its digest.
    assert_eq!(trace.rv[CALL_READS..CALL_READS + 4], le_words(&msg.payload));
    assert_eq!(trace.wv[CALL_WRITES..CALL_WRITES + 4], digest);
}

#[test]
fn an_honest_run_is_accepted() {
    let (system, columns, stmt, msg) = setup();
    let proof = system.prove(&stmt, &msg, &columns, [1; 32]).unwrap();
    system.verify(&stmt, &proof).unwrap();
}

fn rejected_by(result: Result<(), SliceError>) -> &'static str {
    match result {
        Err(SliceError::Rejected { coprocessor, .. }) => coprocessor,
        Err(SliceError::Opening(_)) => "opening",
        other => panic!("expected a rejection, got {other:?}"),
    }
}

/// A verifier with another digest, or another base, rejects an honest proof.
#[test]
fn a_different_statement_is_rejected() {
    let (system, columns, stmt, msg) = setup();
    let proof = system.prove(&stmt, &msg, &columns, [2; 32]).unwrap();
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
    let (system, columns, stmt, msg) = setup();
    let wrong_magic = Message { magic: MAGIC ^ 1, ..msg };
    assert!(matches!(system.prove(&stmt, &wrong_magic, &columns, [3; 32]), Err(SliceError::WitnessMismatch(_))));
    let mut other_payload = msg;
    other_payload.payload[0] ^= 1;
    assert!(matches!(system.prove(&stmt, &other_payload, &columns, [3; 32]), Err(SliceError::WitnessMismatch(_))));
}

/// Tooth: a message with the wrong magic. The program's run (the emitter's columns) says the
/// magic it loaded was right, the memory holds another one. Only the wiring of that response
/// variable to its cycle sees the difference.
#[test]
fn tooth_wrong_magic() {
    let (system, columns, stmt, msg) = setup();
    let forged = Message { magic: MAGIC ^ (1 << 40), ..msg };
    let words = system.table(&forged, &columns).unwrap();
    let checks = system.checks(&stmt);
    let proof = system.prove_table(&stmt, &forged, &columns, words.clone(), &checks, [4; 32]).unwrap();
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "wiring");

    // The checker without those 64 copy constraints accepts.
    let response = (0..IO_WORDS).find(|&w| input_role(w) == Input::Response(6)).unwrap();
    let full = checks.wiring.equal.len();
    let mut weak = checks.clone();
    let row = system.wiring_input_position(response);
    weak.wiring.equal.retain(|&(p, _)| !(row..row + 64).contains(&p));
    assert_eq!(weak.wiring.equal.len(), full - 64);
    let proof = system.prove_table(&stmt, &forged, &columns, words, &weak, [4; 32]).unwrap();
    system.verify_with(&stmt, &proof, &weak).unwrap();
}

/// Tooth: a payload that does not hash to the public digest. The compression is of the real
/// payload, so the call writes the real digest; the forged trace then has the program's four
/// loads return the public digest instead of what was written.
#[test]
fn tooth_stale_digest_reads() {
    let (system, columns, stmt, msg) = setup();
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
    let words = system.table_with_trace(&forged, &columns, &trace).unwrap();
    let checks = system.checks(&stmt);
    // Every copy and constant constraint holds: the forgery is in the memory alone.
    assert!(system.wiring_holds(&checks, &words));
    let proof = system.prove_table(&stmt, &forged, &columns, words.clone(), &checks, [5; 32]).unwrap();
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "ram");

    // The checker without the memory argument accepts a digest of nothing.
    let weak = Checks { ram: false, ..checks };
    let proof = system.prove_table(&stmt, &forged, &columns, words, &weak, [5; 32]).unwrap();
    system.verify_with(&stmt, &proof, &weak).unwrap();
}

/// Tooth: the call hashes something other than the payload in memory. Without the wiring of the
/// message schedule to the call's reads, the compression is of an unrelated block.
#[test]
fn tooth_call_hashes_another_block() {
    let (system, columns, stmt, msg) = setup();
    // Memory holds a different payload; the compression (and so the digest) is of the original.
    let mut forged = msg;
    forged.payload[31] ^= 0x80;
    let mut trace = system.trace(&forged).unwrap();
    let digest = le_words(&stmt.digest);
    trace.wv[CALL_WRITES..CALL_WRITES + 4].copy_from_slice(&digest);
    trace.inc[CALL_WRITES..CALL_WRITES + 4].copy_from_slice(&digest);
    trace.rv[16..20].copy_from_slice(&digest);
    trace.wv[16..20].copy_from_slice(&digest);
    let words = system.table_with_trace(&msg, &columns, &trace).unwrap();
    let checks = system.checks(&stmt);
    let proof = system.prove_table(&stmt, &msg, &columns, words.clone(), &checks, [6; 32]).unwrap();
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "wiring");

    let mut weak = checks.clone();
    let schedule = system.wiring_schedule_positions();
    weak.wiring.equal.retain(|(p, _)| !schedule.contains(p));
    assert_eq!(weak.wiring.equal.len(), checks.wiring.equal.len() - 256);
    let proof = system.prove_table(&stmt, &msg, &columns, words, &weak, [6; 32]).unwrap();
    system.verify_with(&stmt, &proof, &weak).unwrap();
}

/// Tooth: a flipped bit of the committed table after the fact (a different opening).
#[test]
fn tooth_tampered_opening() {
    let (system, columns, stmt, msg) = setup();
    let mut proof = system.prove(&stmt, &msg, &columns, [7; 32]).unwrap();
    proof.opening.pcs.final_coeffs[3] ^= dsig_binfield::BinExt::ONE;
    assert_eq!(rejected_by(system.verify(&stmt, &proof)), "opening");
}

//! The slice proves and verifies any well-formed message, rejects each tampering, and for each
//! tampering a named weakening of the verifier accepts it; every test runs with both SHA-256
//! backends.

use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress_trace, hash_trace, pad, sha256};
use panzk_zkvm::program::*;
use panzk_zkvm::{Backend, Checks, Message, SliceError, Statement, System, le_words};

const BASE: u64 = 4096;
const BACKENDS: [Backend; 2] = [Backend::Fp, Backend::XorAnd];

fn payload(bytes: usize) -> Vec<u8> {
    (0..bytes).map(|i| (7 * i + 3) as u8).collect()
}

fn setup_k(k: usize, backend: Backend) -> (System, Statement, Message) {
    let system = System::embedded_with(k, backend).expect("artifacts");
    let msg = Message::well_formed(&payload(8 * k));
    (system, Statement { base: BASE, digest: sha256(&msg.payload) }, msg)
}

fn setup(backend: Backend) -> (System, Statement, Message) {
    setup_k(4, backend)
}

fn rejected_by(result: Result<(), SliceError>) -> &'static str {
    match result {
        Err(SliceError::Rejected { coprocessor, .. }) => coprocessor,
        Err(SliceError::Opening(_)) => "opening",
        other => panic!("expected a rejection, got {other:?}"),
    }
}

/// Native witness generation (`System::trace` + `System::input_words` + `System::wires`) runs
/// directly from binary inputs with zero `.wit` files, agrees across both `Fp` and `XorAnd`
/// backends for 32B/64B/128B payloads at arbitrary bases, and executes in `< 1 ms` in release mode.
#[test]
fn native_wire_generation_is_sub_millisecond() {
    use std::time::Instant;
    for k in [4, 8, 16] {
        let fp_sys = System::embedded_with(k, Backend::Fp).unwrap();
        let xa_sys = System::embedded_with(k, Backend::XorAnd).unwrap();
        let msg = Message::well_formed(&payload(8 * k));
        let stmt = Statement { base: 1 << 20, digest: sha256(&msg.payload) };

        let t0 = Instant::now();
        let iters = 50u32;
        let mut last_fp = Vec::new();
        let mut last_xa = Vec::new();
        for _ in 0..iters {
            let trace = fp_sys.trace(&msg).unwrap();
            let input = fp_sys.input_words(&stmt, &trace);
            last_fp = fp_sys.wires(&input);
            last_xa = xa_sys.wires(&input);
        }
        let per_call = t0.elapsed() / (2 * iters);
        assert_eq!(last_fp, last_xa, "k = {k}: Fp and XorAnd wire vectors must match");
        let out = fp_sys.output_words(&last_fp);
        assert_eq!((out[VAR_RESULT], out[fp_sys.shape().word_ok()]), (0, 1));
        eprintln!(
            "[panzk-zkvm native wires] k={k} ({}B, {} gates): {:.3} ms/run",
            8 * k,
            fp_sys.gates(),
            per_call.as_secs_f64() * 1e3
        );
        #[cfg(not(debug_assertions))]
        assert!(
            per_call.as_micros() < 1000,
            "k = {k}: expected < 1 ms native wire generation in release mode, got {:?}",
            per_call
        );
    }
}

/// `program.rs` describes the program for every embedded size: on an honest run, every
/// request variable ends as the address of its event's cell and every response variable starts
/// as the value its cycle reads.
#[test]
fn the_schedule_matches_the_program() {
    for backend in BACKENDS {
        for k in [4, 8, 16] {
            let (system, stmt, msg) = setup_k(k, backend);
            let sh = system.shape();
            let trace = system.trace(&msg).unwrap();
            let input = system.input_words(&stmt, &trace);
            let output = system.output_words(&system.wires(&input));
            let digest = le_words(&stmt.digest);
            assert_eq!(input[VAR_BASE], BASE);
            assert_eq!(input[VAR_DIGEST..VAR_DIGEST + 4], digest[..]);
            assert_eq!((output[VAR_RESULT], output[sh.word_ok()], output[sh.word_clock()]), (0, 1, 0), "k = {k}");
            for (cycle, event) in sh.schedule().into_iter().enumerate() {
                match event {
                    Event::Load { request, cell } | Event::CallRead { request, cell, .. } | Event::CallWrite { request, cell, .. } => {
                        assert_eq!(output[request], BASE + 8 * cell as u64, "k = {k}, request of cycle {cycle}");
                    }
                    // An idle cycle reads the last cell, which nothing writes.
                    Event::Idle => assert_eq!(trace.rv[cycle], 0),
                    Event::Input(_) => {}
                }
            }
            assert_eq!(trace.rv[sh.call_reads()..sh.call_reads() + k], le_words(&msg.payload)[..]);
            assert_eq!(trace.wv[sh.call_writes()..sh.call_writes() + 4], digest[..]);
        }
    }
}

#[test]
fn an_honest_run_is_accepted() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
        let proof = system.prove(&stmt, &msg, [1; 32]).unwrap();
        system.verify(&stmt, &proof).unwrap();
    }
}

/// Not one fixed input: a random payload at another base proves and verifies, for 32, 64 and
/// 128 bytes (one, two and three SHA-256 blocks).
#[test]
fn any_payload_is_accepted() {
    for backend in BACKENDS {
        let mut rng = XofRng::from_seed([11; 32]);
        for k in [4, 8, 16] {
            let system = System::embedded_with(k, backend).unwrap();
            assert_eq!(system.shape().blocks(), [1, 2, 3][[4, 8, 16].iter().position(|&x| x == k).unwrap()]);
            let mut payload = vec![0u8; 8 * k];
            rng.fill(&mut payload);
            let msg = Message::well_formed(&payload);
            let stmt = Statement { base: 1 << 20, digest: sha256(&payload) };
            let proof = system.prove(&stmt, &msg, [8; 32]).unwrap();
            system.verify(&stmt, &proof).unwrap();
        }
    }
}

/// Falsifier: a 64-byte payload whose second compression starts from the initial value instead of
/// the first compression's output. Both compressions are honest for their own inputs, the memory
/// holds the second one's output as the digest, and the program accepts it. Only the copies of
/// the second block's `H_in` from the first block's `H_out` see the break.
#[test]
fn falsifier_broken_chain() {
    for backend in BACKENDS {
        let (system, _, msg) = setup_k(8, backend);
        let blocks = pad(&msg.payload);
        assert_eq!(blocks.len(), 2);
        let mut cts = hash_trace(&msg.payload);
        cts[1] = compress_trace(&H0, &blocks[1]);
        let forged_digest: [u8; 32] = core::array::from_fn(|i| (cts[1].h_out[i / 4] >> (24 - 8 * (i % 4))) as u8);
        assert_ne!(forged_digest, sha256(&msg.payload));
        let stmt = Statement { base: BASE, digest: forged_digest };
        let sh = system.shape();
        let mut trace = system.trace(&msg).unwrap();
        let claimed = le_words(&forged_digest);
        let (cw, dl) = (sh.call_writes(), sh.digest_loads());
        trace.wv[cw..cw + 4].copy_from_slice(&claimed);
        trace.inc[cw..cw + 4].copy_from_slice(&claimed);
        trace.rv[dl..dl + 4].copy_from_slice(&claimed);
        trace.wv[dl..dl + 4].copy_from_slice(&claimed);
        let wires = system.wires(&system.input_words(&stmt, &trace));
        let words = system.table_with(&trace, &wires, &cts).unwrap();
        let checks = system.checks(&stmt);
        let proof = system.prove_table_with(&stmt, words.clone(), &cts, &checks, [12; 32]).unwrap();
        assert_eq!(rejected_by(system.verify(&stmt, &proof)), "wiring");

        let mut weak = checks.clone();
        let chain = system.wiring_chain_positions(1);
        weak.wiring.equal.retain(|(p, _)| !chain.contains(p));
        assert_eq!(weak.wiring.equal.len(), checks.wiring.equal.len() - 256);
        let proof = system.prove_table_with(&stmt, words, &cts, &weak, [12; 32]).unwrap();
        system.verify_with(&stmt, &proof, &weak).unwrap();
    }
}

/// A verifier with another digest, or another base, rejects an honest proof.
#[test]
fn a_different_statement_is_rejected() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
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
}

/// The prover has no run for a message that is not well formed, and none for a digest that is
/// not the payload's.
#[test]
fn the_prover_refuses_runs_that_do_not_fit() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
        let wrong_magic = Message { magic: MAGIC ^ 1, ..msg.clone() };
        assert!(matches!(system.prove(&stmt, &wrong_magic, [3; 32]), Err(SliceError::WitnessMismatch(_))));
        let mut other_payload = msg;
        other_payload.payload[0] ^= 1;
        assert!(matches!(system.prove(&stmt, &other_payload, [3; 32]), Err(SliceError::WitnessMismatch(_))));
    }
}

/// Falsifier: a message with the wrong magic, proved with the program's wires of the honest message.
/// The memory holds the forged magic; only the wiring of that response variable to its cycle
/// sees the difference.
#[test]
fn falsifier_wrong_magic() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
        let forged = Message { magic: MAGIC ^ (1 << 40), ..msg.clone() };
        let honest_wires = system.wires(&system.input_words(&stmt, &system.trace(&msg).unwrap()));
        let words = system.table_from(&forged, &system.trace(&forged).unwrap(), &honest_wires).unwrap();
        let checks = system.checks(&stmt);
        let proof = system.prove_table(&stmt, &forged, words.clone(), &checks, [4; 32]).unwrap();
        assert_eq!(rejected_by(system.verify(&stmt, &proof)), "wiring");

        // The checker without those 64 copy constraints accepts.
        let sh = system.shape();
        let response = (0..sh.io_words()).find(|&w| sh.input_role(w) == Input::Response(6)).unwrap();
        let full = checks.wiring.equal.len();
        let mut weak = checks.clone();
        let row = system.wiring_input_position(response);
        weak.wiring.equal.retain(|&(p, _)| !(row..row + 64).contains(&p));
        assert_eq!(weak.wiring.equal.len(), full - 64);
        let proof = system.prove_table(&stmt, &forged, words, &weak, [4; 32]).unwrap();
        system.verify_with(&stmt, &proof, &weak).unwrap();
    }
}

/// Falsifier: the program's run on a wrong magic, with its result wires overwritten to claim `0`.
/// Every copy and constant holds; the gates that compute the result do not.
#[test]
fn falsifier_forged_result() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
        let forged = Message { magic: MAGIC ^ 1, ..msg.clone() };
        let trace = system.trace(&forged).unwrap();
        let mut wires = system.wires(&system.input_words(&stmt, &trace));
        assert_ne!(system.output_words(&wires)[VAR_RESULT], 0);
        let first = system.gates() - 64 * system.shape().io_words() + 64 * VAR_RESULT;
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
}

/// Falsifier: a payload that does not hash to the public digest. The compression is of the real
/// payload, so the call writes the real digest; the forged trace then has the program's four
/// loads return the public digest instead of what was written.
#[test]
fn falsifier_stale_digest_reads() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
        let mut forged = msg.clone();
        forged.payload[9] ^= 0x20;
        assert_ne!(sha256(&forged.payload), stmt.digest);
        let mut trace = system.trace(&forged).unwrap();
        let claimed = le_words(&stmt.digest);
        // Cycles 16..20 load the digest buffer: forge what they read, and keep them read-only.
        // Their increments are the honest ones for writing that value over the real digest, so the
        // read value is the only thing in the trace that is false.
        let real = le_words(&sha256(&forged.payload));
        let dl = system.shape().digest_loads();
        trace.rv[dl..dl + 4].copy_from_slice(&claimed);
        trace.wv[dl..dl + 4].copy_from_slice(&claimed);
        for i in 0..4 {
            trace.inc[dl + i] = claimed[i] ^ real[i];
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
}

/// Falsifier: the call hashes something other than the payload in memory. Without the wiring of the
/// message schedule to the call's reads, the compression is of an unrelated block.
#[test]
fn falsifier_call_hashes_another_block() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
        // Memory holds a different payload; the compression (and so the digest) is of the original.
        let mut forged = msg.clone();
        forged.payload[31] ^= 0x80;
        let mut trace = system.trace(&forged).unwrap();
        let digest = le_words(&stmt.digest);
        let (cw, dl) = (system.shape().call_writes(), system.shape().digest_loads());
        trace.wv[cw..cw + 4].copy_from_slice(&digest);
        trace.inc[cw..cw + 4].copy_from_slice(&digest);
        trace.rv[dl..dl + 4].copy_from_slice(&digest);
        trace.wv[dl..dl + 4].copy_from_slice(&digest);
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
}

/// Falsifier: a flipped coefficient of the opening.
#[test]
fn falsifier_tampered_opening() {
    for backend in BACKENDS {
        let (system, stmt, msg) = setup(backend);
        let mut proof = system.prove(&stmt, &msg, [7; 32]).unwrap();
        proof.opening.pcs.final_coeffs[3] ^= dsig_binfield::BinExt::ONE;
        assert_eq!(rejected_by(system.verify(&stmt, &proof)), "opening");
    }
}

/// The lowered gate table (`PanZk.Zkvm.GatesXorAnd.lower`, what the XOR-AND backend checks)
/// computes the gate table's wires, on every gate, for every embedded size.
#[test]
fn the_lowered_table_computes_the_gates_wires() {
    for k in [4, 8, 16] {
        let (gates, stmt, msg) = setup_k(k, Backend::Fp);
        let (lowered, _, _) = setup_k(k, Backend::XorAnd);
        let input = gates.input_words(&stmt, &gates.trace(&msg).unwrap());
        assert_eq!(gates.wires(&input), lowered.wires(&input), "k = {k}");
    }
}

/// The lowered artifact is bound to the gate table row by row: a lowered table with one row's
/// `C` form changed (here a gate's constant flipped) has the right counts and parses, and the
/// system refuses it.
#[test]
fn rejects_lowered_table_from_another_program() {
    let gates = include_str!("../artifacts/sha_msg.gates");
    let lowered = include_str!("../artifacts/sha_msg.xorand");
    System::new(panzk_zkvm::program::Shape::new(4), gates, Backend::XorAnd, Some(lowered)).unwrap();
    let mut lines: Vec<String> = lowered.lines().map(str::to_owned).collect();
    let k = 1 + lines[1..].iter().position(|l| l.split('|').nth(3).is_some_and(|c| c.trim().starts_with('0'))).unwrap();
    let fields: Vec<String> = lines[k].split('|').map(str::to_owned).collect();
    let c = fields[3].trim().replacen('0', "1", 1);
    lines[k] = format!("{}|{}|{}| {c}", fields[0], fields[1], fields[2]);
    let forged = lines.join("\n") + "\n";
    assert!(panzk_xorand::Circuit::parse(&forged).is_ok());
    assert!(matches!(System::new(panzk_zkvm::program::Shape::new(4), gates, Backend::XorAnd, Some(&forged)), Err(SliceError::Artifact(_))));
}

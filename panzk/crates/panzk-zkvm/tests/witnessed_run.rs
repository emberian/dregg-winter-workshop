//! A run of three witnessed calls of one conversation (Lean `PanZk.WitnessedCall.Run.Example`):
//! one committed system prompt in every request, each later request carrying the earlier answers
//! in holes committed to them, each call notarized by pqtlsn in a session whose statement's
//! `context` chains it to its run, its position and the call before it (fixtures `run-0..2`,
//! pqtlsn-test-support's `workshop_fixtures -- <dir> run`). The three calls are proved by one
//! hiding proof of `witnessed_run.sembook` and checked as a verifier holding the statements, the
//! records and the templates' layouts does: no secret, no plaintext.

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use panzk_zktls::pqtlsn_receipt::{VerifiedReceipt, verify_receipt, witness};
use panzk_zkvm::sem_vm::{SemHidingPolicy, SemOutcome, SemProveOptions};
use panzk_zkvm::witnessed_call::run::{ChainLink, RunCall, check_chain, check_run_statement, execute_run, run_context, run_program};
use panzk_zkvm::witnessed_call::{CallSide, call_settled_root};
use panzk_zkvm::witnessed_text::{layout_blocks, run_salts};

const PROFILE: BinZkProfile = BinZkProfile::Standard128;

/// One call's files: its receipt and pins, and Lean's layout, salts and request bytes.
struct CallFiles {
    receipt: &'static [u8],
    pins: &'static str,
    layout: &'static [u8],
    salts: &'static [u8],
    request: &'static [u8],
    answer_salt: &'static [u8],
}

macro_rules! call_files {
    ($k:literal) => {
        CallFiles {
            receipt: include_bytes!(concat!("../../panzk-zktls/tests/fixtures/pqtlsn/run-", $k, ".pqtlsn")),
            pins: include_str!(concat!("../../panzk-zktls/tests/fixtures/pqtlsn/run-", $k, ".pins.hex")),
            layout: include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".layout")),
            salts: include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".salts")),
            request: include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".request.bin")),
            answer_salt: include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".answer_salt")),
        }
    };
}

const RUN_ID: &[u8; 32] = include_bytes!("../artifacts/sem_vm/witnessed_run_example/run.id");
const CONTEXT_KAT: &[u8; 32] = include_bytes!("../artifacts/sem_vm/witnessed_run_example/context.kat");

fn pins(s: &str) -> Vec<[u8; 32]> {
    s.lines()
        .map(|l| {
            let b: Vec<u8> = (0..l.len()).step_by(2).map(|i| u8::from_str_radix(&l[i..i + 2], 16).unwrap()).collect();
            b.try_into().unwrap()
        })
        .collect()
}

fn links(verified: &[VerifiedReceipt]) -> Vec<ChainLink<'_>> {
    verified.iter().map(|v| ChainLink { statement: &v.statement_bytes, context: v.statement.core.context, auth: [0; 32] }).collect()
}

#[test]
fn three_chained_calls_fold_into_one_receipt_a_fresh_verifier_checks() {
    assert_eq!(run_context(RUN_ID, 1, &[0x11; 32], &[0; 32]), *CONTEXT_KAT, "Lean's known answer of Run.context");
    let files = [call_files!("0"), call_files!("1"), call_files!("2")];

    // The prover: each receipt verified under its seats, its secrets and records, its layout.
    let verified: Vec<VerifiedReceipt> =
        files.iter().map(|f| verify_receipt(f.receipt, &pins(f.pins)).expect("the receipt verifies under its pinned seats")).collect();
    let layouts: Vec<_> = files.iter().map(|f| (layout_blocks(f.layout).unwrap(), run_salts(f.salts).unwrap())).collect();
    for (v, f) in verified.iter().zip(&files) {
        assert_eq!(v.request.as_ref().unwrap().plaintext, f.request, "the notarized request is Lean's request");
    }
    let witnesses: Vec<_> = verified.iter().map(|v| witness(v).unwrap().1).collect();
    let calls: Vec<RunCall<'_>> = witnesses
        .iter()
        .zip(&layouts)
        .zip(&files)
        .map(|((w, (blocks, salts)), f)| RunCall {
            request: CallSide { secret: &w.cats, records: &w.request_records },
            response: CallSide { secret: &w.sats, records: &w.response_records },
            blocks,
            salts,
            text_salt: f.answer_salt.try_into().expect("a 32-byte salt"),
        })
        .collect();
    let prog = run_program().unwrap();
    let t = Instant::now();
    let (execution, reveals) = execute_run(&prog, RUN_ID, &calls).unwrap();
    let exec_time = t.elapsed();
    assert_eq!(execution.statement.outcome, SemOutcome::Ok);
    let t = Instant::now();
    let proof = prog.prove(&execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE), [0x71; 32])).unwrap();
    let prove_time = t.elapsed();
    let receipt = proof.to_bytes();
    let statement = execution.statement.clone();

    // The verifier: the run's statement and proof, and per call the signed statement (checked
    // under its pinned seats above), its records and its template's layout.
    let t = Instant::now();
    let chain = links(&verified);
    check_chain(RUN_ID, &chain).expect("the statements are chained in this order in this run");
    let roots: Vec<[u64; 4]> = verified
        .iter()
        .zip(&layouts)
        .zip(&reveals)
        .map(|((v, (blocks, _)), r)| {
            let core = &v.statement.core;
            call_settled_root((&core.cats_commit, &v.receipt.request_records), (&core.sats_commit, &v.receipt.response_records), blocks, r)
                .unwrap()
        })
        .collect();
    // The carries (Lean `Run.CarryOk`, a check on public data): each answer's commitment, which the
    // proof binds in its call's root, is the commitment of a hole in every later request's layout.
    for (j, r) in reveals.iter().enumerate() {
        let c: Vec<u64> = r.text_commitment.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
        for (blocks, _) in &layouts[j + 1..] {
            let words: Vec<u64> = blocks.iter().flatten().copied().collect();
            assert!(words.windows(4).any(|w| w == c.as_slice()), "answer {j} is carried into every later request");
        }
    }
    check_run_statement(&statement, RUN_ID, &roots).unwrap();
    prog.verify(&statement, &proof, &SemHidingPolicy::new(PROFILE)).unwrap();
    let verify_time = t.elapsed();

    // The same calls in another order, or with one left out, are not this statement, and their
    // statements are not a chain of this run.
    let mut swapped = roots.clone();
    swapped.swap(0, 1);
    assert!(check_run_statement(&statement, RUN_ID, &swapped).is_err());
    assert!(check_run_statement(&statement, RUN_ID, &roots[..2]).is_err());
    assert!(check_run_statement(&statement, &[0; 32], &roots).is_err());
    let mut reordered = links(&verified);
    reordered.swap(1, 2);
    assert!(check_chain(RUN_ID, &reordered).is_err());
    assert!(check_chain(RUN_ID, &chain[1..]).is_err());
    assert!(check_chain(&[0; 32], &chain).is_err());

    let public: usize = verified
        .iter()
        .map(|v| v.statement_bytes.len() + v.receipt.request_records.iter().chain(&v.receipt.response_records).map(Vec::len).sum::<usize>())
        .sum();
    for r in &reveals {
        assert_eq!((r.model.as_slice(), r.stop.as_slice()), (&b"\"claude-opus-4-5\""[..], &b"\"end_turn\""[..]));
    }
    println!(
        "run of {} calls: receipt {} B; statements and records a verifier holds {public} B; lanes per region {:?}; native run {exec_time:?}; prove {prove_time:?}; verify (chain, roots, proof) {verify_time:?}",
        calls.len(),
        receipt.len(),
        execution.activation_counts
    );
}

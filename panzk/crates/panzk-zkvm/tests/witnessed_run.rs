//! A run of four witnessed calls (Lean `PanZk.WitnessedCall.Run.Example`): three calls of one
//! conversation with a model API (one committed system prompt in every request, each later
//! request carrying the earlier answers in holes committed to them) and a tool call that files the
//! last answer as a note (its body's hole committed to that answer; the tool answers one JSON
//! document, read by the call book's `shape_json`). Each call is notarized by pqtlsn in a session
//! whose statement's `context` chains it to its run, its position and the call before it
//! (fixtures `run-0..3`, pqtlsn-test-support's `workshop_fixtures -- <dir> run`). The four calls are proved by one
//! hiding proof of `witnessed_run.sembook` under the run's public envelope
//! ([`RunEnvelope::for_params`] of [`RunParams::SHORT_TOOL_TURN`]) and checked as a verifier holding the
//! statements, the records and the templates' layouts does: no secret, no plaintext, and a
//! statement it builds itself. A run of other calls, with other counts of header lines, events,
//! JSON values and bytes, gives a proof of the same shape and a statement that differs only in
//! the settled root of its calls and the cell of its root record, both functions of public data.

use std::time::Instant;

/// The salt the tool call's committed reveal is committed under.
const SAVED_SALT: [u8; 32] = [0x5a; 32];

use dsig_binfield::BinZkProfile;
use panzk_zktls::pqtlsn_receipt::{VerifiedReceipt, verify_receipt, witness};
use panzk_zkvm::sem_vm::{SemHidingPolicy, SemOutcome, SemProveOptions, SemVmZkProof};
use panzk_zkvm::witnessed_call::run::{
    ChainLink, RunCall, RunEnvelope, RunParams, check_chain, committed_runs, execute_run, run_context, run_program,
};
use panzk_zkvm::witnessed_call::{CallSide, RespShape, ResponseKind, call_settled_root};
use panzk_zkvm::witnessed_response::{JsonReveal, JsonRevealSpec, PathSeg, value_commitment};
use panzk_zkvm::witnessed_text::{layout_blocks, run_salts};

const PROFILE: BinZkProfile = BinZkProfile::Standard128;

/// One call's files: its receipt and pins, and Lean's layout, salts and request bytes.
struct CallFiles {
    receipt: &'static [u8],
    pins: &'static str,
    layout: &'static [u8],
    salts: &'static [u8],
    request: &'static [u8],
    /// The salt of a model call's answer commitment; `None` for the tool call.
    answer_salt: Option<&'static [u8]>,
}

macro_rules! call_files {
    ($k:literal, tool) => {
        CallFiles { answer_salt: None, ..call_files!(@ $k) }
    };
    ($k:literal) => {
        CallFiles {
            answer_salt: Some(include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".answer_salt"))),
            ..call_files!(@ $k)
        }
    };
    (@ $k:literal) => {
        CallFiles {
            receipt: include_bytes!(concat!("../../panzk-zktls/tests/fixtures/pqtlsn/run-", $k, ".pqtlsn")),
            pins: include_str!(concat!("../../panzk-zktls/tests/fixtures/pqtlsn/run-", $k, ".pins.hex")),
            layout: include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".layout")),
            salts: include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".salts")),
            request: include_bytes!(concat!("../artifacts/sem_vm/witnessed_run_example/call", $k, ".request.bin")),
            answer_salt: None,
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

/// The parts of a hiding proof whose sizes a receiver sees, beside the opening's multiproof (whose
/// sibling count follows the Fiat-Shamir queries).
fn silhouette(p: &SemVmZkProof) -> Vec<usize> {
    let mut s = vec![
        p.regions.inner().byte_len(),
        p.wiring.inner().byte_len(),
        p.opening.batch_byte_len(),
    ];
    s.extend(p.regions.inner().inners.iter().map(Vec::len));
    for l in p.exec_links.iter().chain(&p.arena_link).chain(&p.hash_link) {
        s.extend([l.inner().byte_len(), l.added_bytes(), l.inner().t_vals.len(), l.inner().index_rounds.len()]);
    }
    s
}

#[test]
fn four_chained_calls_with_a_tool_call_fold_into_one_receipt_a_fresh_verifier_checks() {
    assert_eq!(run_context(RUN_ID, 1, &[0x11; 32], &[0; 32]), *CONTEXT_KAT, "Lean's known answer of Run.context");
    let files = [call_files!("0"), call_files!("1"), call_files!("2"), call_files!("3", tool)];
    const N: u64 = 4;

    // The prover: each receipt verified under its seats, its secrets and records, its layout.
    let verified: Vec<VerifiedReceipt> =
        files.iter().map(|f| verify_receipt(f.receipt, &pins(f.pins)).expect("the receipt verifies under its pinned seats")).collect();
    let layouts: Vec<_> = files.iter().map(|f| (layout_blocks(f.layout).unwrap(), run_salts(f.salts).unwrap())).collect();
    for (v, f) in verified.iter().zip(&files) {
        assert_eq!(v.request.as_ref().unwrap().plaintext, f.request, "the notarized request is Lean's request");
    }
    let witnesses: Vec<_> = verified.iter().map(|v| witness(v).unwrap().1).collect();
    let call = |k: usize| RunCall {
        request: CallSide { secret: &witnesses[k].cats, records: &witnesses[k].request_records },
        response: CallSide { secret: &witnesses[k].sats, records: &witnesses[k].response_records },
        blocks: &layouts[k].0,
        salts: &layouts[k].1,
        kind: match files[k].answer_salt {
            Some(salt) => ResponseKind::ModelApi { text_salt: salt.try_into().expect("a 32-byte salt") },
            // The tool's answer reveals its note's `id`, shown, and whether it was `saved`, committed.
            None => ResponseKind::Json(vec![
                JsonRevealSpec::Shown(vec![PathSeg::Key(b"id".to_vec())]),
                JsonRevealSpec::Committed(vec![PathSeg::Key(b"saved".to_vec())], SAVED_SALT),
            ]),
        },
    };
    let calls: Vec<RunCall<'_>> = (0..N as usize).map(call).collect();
    let prog = run_program().unwrap();
    let envelope = RunEnvelope::for_params(&prog, &RunParams::SHORT_TOOL_TURN, N).unwrap();
    let t = Instant::now();
    let (execution, reveals) = execute_run(&prog, &envelope, RUN_ID, &calls).unwrap();
    assert_eq!(
        reveals[3],
        RespShape::Json(vec![
            JsonReveal::Shown { path: vec![PathSeg::Key(b"id".to_vec())], value: b"\"note-7\"".to_vec() },
            JsonReveal::Committed { path: vec![PathSeg::Key(b"saved".to_vec())], commitment: value_commitment(&SAVED_SALT, b"true") },
        ]),
        "the tool's answer is one JSON document, its note's id shown and its saved flag committed"
    );
    let exec_time = t.elapsed();
    assert_eq!(execution.statement.outcome, SemOutcome::Ok);
    let t = Instant::now();
    let proof = prog.prove(&execution, &SemProveOptions::with_fixed_seed_for_testing(envelope.policy(PROFILE), [0x71; 32])).unwrap();
    let prove_time = t.elapsed();
    let receipt = proof.to_bytes();

    // The verifier: the run's proof, and per call the signed statement (checked under its pinned
    // seats above), its records, its template's layout and its reveals. It computes the envelope
    // from the parameters and builds the statement itself.
    let t = Instant::now();
    let envelope_v = RunEnvelope::for_params(&prog, &RunParams::SHORT_TOOL_TURN, N).unwrap();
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
    // proof binds in its call's root, is the commitment of a hole in every later request's layout:
    // the later model calls' and, for the last answer, the tool call's.
    let holds = |blocks: &[[u64; 4]], c: &[u8; 32]| {
        let c: Vec<u64> = c.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
        blocks.iter().flatten().copied().collect::<Vec<u64>>().windows(4).any(|w| w == c.as_slice())
    };
    for (j, r) in reveals[..3].iter().enumerate() {
        let r = r.model_api().expect("a model API's response");
        for k in j + 1..N as usize {
            if k < 3 || j == 2 {
                assert!(holds(&layouts[k].0, &r.text_commitment), "answer {j} is carried into request {k}");
            }
        }
    }
    let blocks: Vec<&[[u64; 4]]> = layouts.iter().map(|(b, _)| b.as_slice()).collect();
    let statement = envelope_v.statement(&prog, RUN_ID, &roots, &blocks, &reveals).unwrap();
    prog.verify(&statement, &proof, &envelope_v.policy(PROFILE)).unwrap();
    let verify_time = t.elapsed();
    assert_eq!(statement, envelope.envelope.quantize_statement(&prog, &execution.statement), "the verifier's statement is the proof's");

    // The same calls in another order, or under another run identifier, are another statement;
    // the proof is refused under it, under the envelope of other parameters and without one.
    let mut swapped = roots.clone();
    swapped.swap(0, 1);
    let other = envelope_v.statement(&prog, RUN_ID, &swapped, &blocks, &reveals).unwrap();
    assert!(prog.verify(&other, &proof, &envelope_v.policy(PROFILE)).is_err());
    let other = envelope_v.statement(&prog, &[0; 32], &roots, &blocks, &reveals).unwrap();
    assert!(prog.verify(&other, &proof, &envelope_v.policy(PROFILE)).is_err());
    assert!(envelope_v.statement(&prog, RUN_ID, &roots[..3], &blocks[..3], &reveals[..3]).is_err());
    // The tool call's shape is public: under a model API's shape (any reveals) its root is another.
    let mut as_model = reveals.clone();
    as_model[3] = reveals[2].clone();
    let v3 = &verified[3];
    let root3 = call_settled_root(
        (&v3.statement.core.cats_commit, &v3.receipt.request_records),
        (&v3.statement.core.sats_commit, &v3.receipt.response_records),
        &layouts[3].0,
        &as_model[3],
    )
    .unwrap();
    let mut roots_model = roots.clone();
    roots_model[3] = root3;
    let other = envelope_v.statement(&prog, RUN_ID, &roots_model, &blocks, &as_model).unwrap();
    assert!(prog.verify(&other, &proof, &envelope_v.policy(PROFILE)).is_err());
    let wider = RunEnvelope::for_params(&prog, &RunParams { events: 4 * RunParams::SHORT_TOOL_TURN.events, ..RunParams::SHORT_TOOL_TURN }, N).unwrap();
    assert_ne!(wider.envelope, envelope_v.envelope);
    let wider_statement = wider.statement(&prog, RUN_ID, &roots, &blocks, &reveals).unwrap();
    assert!(prog.verify(&wider_statement, &proof, &wider.policy(PROFILE)).is_err());
    assert!(prog.verify(&statement, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).is_err());
    let mut reordered = links(&verified);
    reordered.swap(1, 2);
    assert!(check_chain(RUN_ID, &reordered).is_err());
    assert!(check_chain(RUN_ID, &chain[1..]).is_err());
    assert!(check_chain(&[0; 32], &chain).is_err());

    // A run of other calls under the same envelope: the last model call three times, then the
    // tool call. Its regions run other numbers of times; its proof has the same shape and its
    // statement differs from the first run's only in the settled root and the root record's cell,
    // which the verifier computes from the calls' public data.
    let pick = |k: usize| if k < 3 { 2 } else { 3 };
    let repeated: Vec<RunCall<'_>> = (0..N as usize).map(|k| call(pick(k))).collect();
    let (exec_b, reveals_b) = execute_run(&prog, &envelope, RUN_ID, &repeated).unwrap();
    assert_ne!(exec_b.activation_counts, execution.activation_counts);
    let t = Instant::now();
    let proof_b = prog.prove(&exec_b, &SemProveOptions::with_fixed_seed_for_testing(envelope.policy(PROFILE), [0x72; 32])).unwrap();
    let prove_time_b = t.elapsed();
    let roots_b: Vec<[u64; 4]> = (0..N as usize)
        .map(|k| {
            let v = &verified[pick(k)];
            call_settled_root(
                (&v.statement.core.cats_commit, &v.receipt.request_records),
                (&v.statement.core.sats_commit, &v.receipt.response_records),
                &layouts[pick(k)].0,
                &reveals_b[k],
            )
            .unwrap()
        })
        .collect();
    let blocks_b: Vec<&[[u64; 4]]> = (0..N as usize).map(|k| blocks[pick(k)]).collect();
    let statement_b = envelope_v.statement(&prog, RUN_ID, &roots_b, &blocks_b, &reveals_b).unwrap();
    prog.verify(&statement_b, &proof_b, &envelope_v.policy(PROFILE)).unwrap();
    assert_eq!(proof_b.trace_shape, proof.trace_shape);
    assert_eq!(silhouette(&proof_b), silhouette(&proof));
    let same_fields = |s: &panzk_zkvm::sem_vm::SemVmStatement| {
        (s.entry_region, s.arg0, s.arg1, s.fuel_limit, s.pre_root, s.fuel_out, s.outcome, s.args.clone(), s.outs.clone())
    };
    assert_eq!(same_fields(&statement_b), same_fields(&statement));
    let committed: Vec<u64> = blocks.iter().map(|b| committed_runs(b).unwrap()).collect();
    assert_eq!(statement.ret0, envelope.root_cell(&committed, &reveals));
    let committed_b: Vec<u64> = blocks_b.iter().map(|b| committed_runs(b).unwrap()).collect();
    assert_eq!(statement_b.ret0, envelope.root_cell(&committed_b, &reveals_b));

    // The same run under the envelope of an agent turn, and without an envelope: what hiding costs.
    let agent = RunEnvelope::for_params(&prog, &RunParams::AGENT_TURN, N).unwrap();
    let (exec_agent, _) = execute_run(&prog, &agent, RUN_ID, &calls).unwrap();
    let t = Instant::now();
    let proof_agent = prog.prove(&exec_agent, &SemProveOptions::with_fixed_seed_for_testing(agent.policy(PROFILE), [0x73; 32])).unwrap();
    let prove_agent = t.elapsed();
    let t = Instant::now();
    prog.verify(&agent.statement(&prog, RUN_ID, &roots, &blocks, &reveals).unwrap(), &proof_agent, &agent.policy(PROFILE)).unwrap();
    let verify_agent = t.elapsed();
    let t = Instant::now();
    let proof_plain = prog.prove(&execution, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [0x74; 32])).unwrap();
    let prove_plain = t.elapsed();
    let t = Instant::now();
    prog.verify(&execution.statement, &proof_plain, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
    let verify_plain = t.elapsed();
    println!(
        "agent turn: lanes per region (log2) {:?}, arena 2^{}, sponge table 2^{}; receipt {} B, prove {prove_agent:?}, verify {verify_agent:?}",
        agent.envelope.region_lane_vars,
        agent.envelope.arena.unwrap().log_k,
        agent.envelope.hash_log_instances.unwrap(),
        proof_agent.to_bytes().len()
    );
    println!(
        "no envelope: trace shape {:?}; receipt {} B, prove {prove_plain:?}, verify {verify_plain:?}",
        proof_plain.trace_shape,
        proof_plain.to_bytes().len()
    );

    let public: usize = verified
        .iter()
        .map(|v| v.statement_bytes.len() + v.receipt.request_records.iter().chain(&v.receipt.response_records).map(Vec::len).sum::<usize>())
        .sum();
    for r in &reveals[..3] {
        let r = r.model_api().expect("a model API's response");
        assert_eq!((r.model.as_slice(), r.stop.as_slice()), (&b"\"claude-opus-4-5\""[..], &b"\"end_turn\""[..]));
    }
    println!(
        "run of {} calls under {:?}: lanes per region (log2) {:?}, arena 2^{} words ({} cells laid out), sponge table 2^{}, fuel bucket {}; \
         activations {:?} and, the last model call three times and the tool call, {:?}; receipt {} B (the other run's {} B); statements and records a verifier holds \
         {public} B; native run {exec_time:?}; prove {prove_time:?} (the other run {prove_time_b:?}); verify (chain, roots, statement, proof) \
         {verify_time:?}",
        calls.len(),
        envelope.params,
        envelope.envelope.region_lane_vars,
        envelope.envelope.arena.unwrap().log_k,
        envelope.arena_cells,
        envelope.envelope.hash_log_instances.unwrap(),
        envelope.envelope.resolved_fuel_bucket(&prog).fuel_envelope,
        execution.activation_counts,
        exec_b.activation_counts,
        receipt.len(),
        proof_b.to_bytes().len(),
    );
}

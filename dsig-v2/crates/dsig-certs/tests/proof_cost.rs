//! Proof size and time of the three logic certificates on their pinned fixtures, one `ROW` line
//! of JSON per workload: the RBAC `datalog` program, the tool `policy` (stratified) and the heap
//! machine (`linear`). `COST_RUNS` sets the number of timed runs (default 7); times are medians.
//!
//! Run with `--nocapture --test-threads=1`. The byte counts are exact; the times are of the box.

use dsig_certs::datalog::{DatalogCircuit, Fact};
use dsig_certs::linear::{HeapCertificate, Instr, Mach};
use dsig_certs::stratified::StratCircuit;
use dsig_field::rng::XofRng;
use std::time::Instant;

fn runs() -> usize {
    std::env::var("COST_RUNS").ok().and_then(|v| v.parse().ok()).unwrap_or(7)
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.total_cmp(b));
    xs[xs.len() / 2]
}

/// Times `prove` and `verify` over [`runs`] runs after one untimed run, and prints the row.
fn row<P>(name: &str, mut prove: impl FnMut(u8) -> P, verify: impl Fn(&P), bytes: impl Fn(&P) -> usize) {
    let warm = prove(0);
    verify(&warm);
    let (mut proving, mut verifying, mut size) = (Vec::new(), Vec::new(), 0);
    for i in 0..runs() {
        let started = Instant::now();
        let proof = prove(i as u8 + 1);
        proving.push(started.elapsed().as_secs_f64() * 1e3);
        let started = Instant::now();
        verify(&proof);
        verifying.push(started.elapsed().as_secs_f64() * 1e3);
        size = bytes(&proof);
    }
    println!(
        "ROW {{\"name\": \"{name}\", \"proof_bytes\": {size}, \"prove_ms\": {:.3}, \"verify_ms\": {:.3}, \"runs\": {}}}",
        median(proving),
        median(verifying),
        runs()
    );
}

#[test]
fn cost_datalog_rbac() {
    let c = DatalogCircuit::rbac();
    let p = c.program();
    let edb: Vec<Fact> = vec![
        p.fact("role", &[7, 1]).unwrap(),
        p.fact("inherits", &[1, 2]).unwrap(),
        p.fact("inherits", &[2, 3]).unwrap(),
        p.fact("grants", &[3, 42]).unwrap(),
        p.fact("grants", &[1, 5]).unwrap(),
    ];
    let goal = p.fact("allow", &[7, 42]).unwrap();
    row(
        "ours_datalog_rbac",
        |s| c.prove(&edb, &goal, &mut XofRng::from_seed([s; 32])).expect("prove"),
        |proof| c.verify(&edb, &goal, proof).expect("verifies"),
        |proof| proof.to_bytes().len(),
    );
}

#[test]
fn cost_policy_tool() {
    let c = StratCircuit::policy_tool();
    let p = c.program();
    let k = |n: &str| p.constant(n).expect("named constant");
    let (assistant, read_file, payroll, ops) = (k("assistant"), k("read_file"), k("payroll"), k("ops"));
    let edb = vec![
        p.fact("call", &[assistant, read_file, payroll]).unwrap(),
        p.fact("member", &[assistant, ops]).unwrap(),
        p.fact("team_grant", &[ops, read_file]).unwrap(),
        p.fact("sensitive", &[payroll]).unwrap(),
        p.fact("approved", &[assistant, payroll]).unwrap(),
    ];
    let goal = p.fact("permitted", &[assistant, read_file, payroll]).unwrap();
    row(
        "ours_policy_tool",
        |s| c.prove(&edb, &goal, &mut XofRng::from_seed([s; 32])).expect("prove"),
        |proof| c.verify(&edb, &goal, proof).expect("verifies"),
        |proof| proof.to_bytes().len(),
    );
}

#[test]
fn cost_heap_machine() {
    let c = HeapCertificate::fixture();
    let prog = vec![Instr::Alloc(0), Instr::Store(0, 1), Instr::Load(2, 0), Instr::Free(0), Instr::Halt];
    let start = Mach { pc: 0, regs: vec![0, 7, 0], heap: vec![None, None] };
    let end = Mach { pc: 4, regs: vec![0, 7, 7], heap: vec![None, None] };
    row(
        "ours_linear_heap",
        |s| c.prove(&prog, &start, &mut XofRng::from_seed([s; 32])).expect("prove").1,
        |proof| c.verify(&prog, &start, &end, proof).expect("verifies"),
        |proof| proof.to_bytes().len(),
    );
}

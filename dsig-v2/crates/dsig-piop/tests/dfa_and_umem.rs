//! Soundness and negative falsifiers (`S6` audit regressions) for `dfa_routing.dsig.cbor` and `umem_rw.dsig.cbor`.

mod common;

use common::{DFA_CBOR, DFA_PIN, Rejected, UMEM_CBOR, UMEM_PIN, load, run, set, umem_witness};
use dsig_piop::{VerifyError, Witness};

fn dfa_step(q: u64, a: u64) -> u64 {
    if a == 3 {
        0
    } else if q == 0 {
        u64::from(a == 1)
    } else {
        1
    }
}

fn dfa_witness<'d>(desc: &'d dsig_piop::PiopDescriptor, syms: &[u64; 16]) -> Witness<'d> {
    let mut w = Witness::new(desc);
    let mut st = [0u64; 16];
    let mut nxt = [0u64; 16];
    let mut nxt_acc = [0u64; 16];
    let mut mult = [0u64; 8];
    let mut q = 0u64;
    for i in 0..16 {
        st[i] = q;
        let qn = dfa_step(q, syms[i]);
        nxt[i] = qn;
        nxt_acc[i] = u64::from(qn == 1);
        mult[(q * 4 + syms[i]) as usize] += 1;
        q = qn;
    }
    set(&mut w, "step", "sym", syms);
    set(&mut w, "step", "st", &st);
    set(&mut w, "step", "nxt", &nxt);
    set(&mut w, "step", "nxt_acc", &nxt_acc);
    set(&mut w, "delta", "m", &mult);
    set(&mut w, "bnd", "end_st", &[0, q]);
    w
}

#[test]
fn dfa_routing_accepts_valid_packet_and_rejects_non_accepting_word() {
    let desc = load(DFA_CBOR, DFA_PIN);
    // Token 1 enters state 1; payload tokens 0, 2 stay in 1 -> ends in accepting state 1.
    let good = [1, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 2];
    let _ = run(&dfa_witness(&desc, &good)).expect("accepting packet verifies");

    // Ending with delimiter 3 resets to state 0 (non-accepting): because `is_last` is
    // preprocessed `[0..0, 1]`, the prover cannot zero `is_last` and must be rejected!
    let bad = [1, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 3];
    // The run itself is honest (`dfa_delta` and `dfa_run` balance), so only `final_accepts` fails.
    let r = run(&dfa_witness(&desc, &bad));
    assert_eq!(r.unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "step".into() }));
}

#[test]
fn umem_rw_accepts_causal_execution_and_rejects_time_travel() {
    let desc = load(UMEM_CBOR, UMEM_PIN);
    // Program of 2 live operations on (dom=7, addr=0), initially 0:
    //   step 0: READ  (dom=7, addr=0) -> must read 0
    //   step 1: WRITE (dom=7, addr=0, val=5) -> writes 5
    let build_umem = |clk0, prev0, read0, clk1, prev1, read1, final_clk0, final_val0| {
        umem_witness(&desc, clk0, prev0, read0, clk1, prev1, read1, final_clk0, final_val0)
    };

    // Causal execution: step 0 at clk=1 reads 0, step 1 at clk=2 writes 5 -> accepted!
    let honest = build_umem(1, 0, 0, 2, 1, 0, 2, 5);
    let _ = run(&honest).expect("causal execution verifies");

    // Time-travel forgery (`S6`): prover assigns clk(step 1) = 1, clk(step 0) = 2 so step 0 reads 5!
    // Rejected by `clk_step_bind` (`live * (clk - step - 1) = 0`)!
    let time_travel = build_umem(2, 1, 5, 1, 0, 0, 2, 5);
    assert!(run(&time_travel).is_err(), "time-travel clock swap must be rejected");
}

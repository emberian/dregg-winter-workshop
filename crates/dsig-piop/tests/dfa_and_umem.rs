//! Soundness and negative teeth (`S6` audit regressions) for `dfa_routing.dsig.cbor` and `umem_rw.dsig.cbor`.

mod common;

use common::{load, run, set};
use dsig_piop::Witness;

const DFA_CBOR: &[u8] = include_bytes!("../descriptors/dfa_routing.dsig.cbor");
const DFA_PIN: &str = "6a71d92e00ef010b437abca322caafc8ce0047372cf0d2812c904cac3a675fe4";

const UMEM_CBOR: &[u8] = include_bytes!("../descriptors/umem_rw.dsig.cbor");
const UMEM_PIN: &str = "c5e494d43da54babb63a785c7a0f76a52b170d66a29a40b43a837446787b12a9";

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
    set(&mut w, "step", "live", &[1; 16]);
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
    assert!(run(&dfa_witness(&desc, &bad)).is_err(), "rejected word must fail dfa_routing");
}

#[test]
fn umem_rw_accepts_causal_execution_and_rejects_time_travel() {
    let desc = load(UMEM_CBOR, UMEM_PIN);
    // Program of 2 live operations on (dom=7, addr=0), initially 0:
    //   step 0: READ  (dom=7, addr=0) -> must read 0
    //   step 1: WRITE (dom=7, addr=0, val=5) -> writes 5
    let build_umem = |clk0: u64, prev0: u64, read0: u64, clk1: u64, prev1: u64, read1: u64, final_clk0: u64, final_val0: u64| {
        let mut w = Witness::new(&desc);
        let mut dom = [0u64; 32];
        let mut addr = [0u64; 32];
        let mut is_write = [0u64; 32];
        let mut write_val = [0u64; 32];
        let mut live = [0u64; 32];
        let mut prev_clk = [0u64; 32];
        let mut clk = [0u64; 32];
        let mut read_val = [0u64; 32];
        let mut new_val = [0u64; 32];

        // step 0: read
        dom[0] = 7;
        addr[0] = 0;
        is_write[0] = 0;
        write_val[0] = 0;
        live[0] = 1;
        prev_clk[0] = prev0;
        clk[0] = clk0;
        read_val[0] = read0;
        new_val[0] = read0;

        // step 1: write 5
        dom[1] = 7;
        addr[1] = 0;
        is_write[1] = 1;
        write_val[1] = 5;
        live[1] = 1;
        prev_clk[1] = prev1;
        clk[1] = clk1;
        read_val[1] = read1;
        new_val[1] = 5;

        let mut range_m = [0u64; 32];
        for s in 0..2 {
            let gap = clk[s].wrapping_sub(prev_clk[s]).wrapping_sub(1);
            if gap < 32 {
                range_m[gap as usize] += 1;
            }
        }

        set(&mut w, "mem_op", "dom", &dom);
        set(&mut w, "mem_op", "addr", &addr);
        set(&mut w, "mem_op", "is_write", &is_write);
        set(&mut w, "mem_op", "write_val", &write_val);
        set(&mut w, "mem_op", "live", &live);
        set(&mut w, "mem_op", "prev_clk", &prev_clk);
        set(&mut w, "mem_op", "clk", &clk);
        set(&mut w, "mem_op", "read_val", &read_val);
        set(&mut w, "mem_op", "new_val", &new_val);

        let mut if_dom = [7u64; 16];
        let if_init = [0u64; 16];
        let mut if_fclk = [0u64; 16];
        let mut if_fval = [0u64; 16];
        if_dom[0] = 7;
        if_fclk[0] = final_clk0;
        if_fval[0] = final_val0;
        set(&mut w, "init_final", "dom", &if_dom);
        set(&mut w, "init_final", "init_val", &if_init);
        set(&mut w, "init_final", "final_clk", &if_fclk);
        set(&mut w, "init_final", "final_val", &if_fval);
        set(&mut w, "range", "m", &range_m);
        w
    };

    // Causal execution: step 0 at clk=1 reads 0, step 1 at clk=2 writes 5 -> accepted!
    let honest = build_umem(1, 0, 0, 2, 1, 0, 2, 5);
    let _ = run(&honest).expect("causal execution verifies");

    // Time-travel forgery (`S6`): prover assigns clk(step 1) = 1, clk(step 0) = 2 so step 0 reads 5!
    // Rejected by `clk_step_bind` (`live * (clk - step - 1) = 0`)!
    let time_travel = build_umem(2, 1, 5, 1, 0, 0, 2, 5);
    assert!(run(&time_travel).is_err(), "time-travel clock swap must be rejected");
}

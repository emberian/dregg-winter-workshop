// SPDX-License-Identifier: AGPL-3.0-or-later
//! One Step consumes the copy of the binding carried beside a Pool5 spend.
//! The receiver supplies the independently expected 37 public words and
//! renewal context. The Base must link these words to its proof rows.
//! This transition checks their form. Cross-transaction freshness and tree
//! updates belong to the ledger.

use dsig_sheetpan::transition::prefix::{Accepted, Ports, Program};
use dsig_slab::word_ops::{ShiftOp, WordLin, WordSystem};

const STATE: usize = 41;
const PUBLIC: usize = 37;
const CLEARED: usize = STATE + 4;
const AUX: usize = 9; // three ORs across limbs, six within the resulting word

fn equal(rows: &mut WordSystem, i: usize, j: usize) {
    let diff = WordLin::word(i).xor_with(&WordLin::word(j));
    rows.push_lin(&WordLin::zero(), &WordLin::zero(), &diff);
}

// a | b = a ^ b ^ (a & b). The witness provides the result of each OR.
fn or(rows: &mut WordSystem, trace: &mut Vec<u64>, a: WordLin, b: WordLin) -> WordLin {
    let result = WordLin::word(trace.len());
    rows.push_lin(&a, &b, &a.xor_with(&b).xor_with(&result));
    trace.push(a.eval(trace) | b.eval(trace));
    result
}

fn nonzero(rows: &mut WordSystem, trace: &mut Vec<u64>, limbs: [WordLin; 4]) {
    let [mut acc, b, c, d] = limbs;
    for limb in [b, c, d] {
        acc = or(rows, trace, acc, limb);
    }
    for shift in [1, 2, 4, 8, 16, 32] {
        let shifted = WordLin::shifted(trace.len() - 1, ShiftOp::Srl(shift));
        acc = or(rows, trace, acc, shifted);
    }
    let one = WordLin::from_const(1);
    rows.push_lin(&acc, &one, &one);
}

fn transition(start: &[u64; STATE]) -> (Program, Vec<u64>) {
    let mut rows = WordSystem::new(CLEARED + 4 * AUX);
    let mut trace = start.to_vec();
    trace.resize(CLEARED, 0);
    for i in 0..4 {
        equal(&mut rows, 33 + i, PUBLIC + i);
    }
    let limbs = |at: usize| std::array::from_fn(|i| WordLin::word(at + i));
    let different = std::array::from_fn(|i| WordLin::word(8 + i).xor_with(&WordLin::word(12 + i)));
    for value in [limbs(8), limbs(12), different, limbs(33)] {
        nonzero(&mut rows, &mut trace, value);
    }
    let ports = Ports {
        state_in: (0..STATE).collect(),
        state_out: (0..PUBLIC).chain(STATE..CLEARED).collect(),
        public: (PUBLIC..STATE).collect(),
        // A Renew withdraws zero of the zero public asset. The context
        // becomes zero, which cannot match a second nonzero binding.
        fixed: (28..33).chain(STATE..CLEARED).map(|i| (i, 0)).collect(),
    };
    (Program::new(rows, ports, &[]).unwrap(), trace)
}

// Tree registration requires a Join. Only a Step is admissible at count one.
fn equal_join() -> Program {
    let mut rows = WordSystem::new(2 * STATE);
    for i in 0..STATE {
        equal(&mut rows, i, STATE + i);
    }
    let ports = Ports {
        state_in: (0..2 * STATE).collect(),
        state_out: (0..STATE).collect(),
        ..Ports::default()
    };
    Program::new(rows, ports, &[]).unwrap()
}

pub(super) fn renew_step(start: &[u64; STATE]) -> (Program, Program, Vec<u64>, Accepted) {
    let (step, trace) = transition(start);
    step.check(start, &trace).unwrap();
    let mut state = start.to_vec();
    state[PUBLIC..].fill(0);
    let public = start[PUBLIC..].to_vec();
    assert_eq!(step.state_of(&trace), state);
    assert_eq!(step.public_of(&trace), public);
    let digest = step.digest(step.leaf_digest(start).unwrap(), &public, &state).unwrap();
    (step, equal_join(), trace, Accepted { state, public, digest })
}

#[test]
fn renewal_consumes_context_and_checks_both_nullifiers() {
    let mut start = [0; STATE];
    start[11] = 1 << 63;
    start[15] = (1 << 63) | 1;
    start[36] = 1 << 63;
    start[40] = start[36];
    let (step, join, trace, after) = renew_step(&start);
    let reject = |changed: [u64; STATE]| {
        // Recompute all advice. Only the original registration is trusted.
        let (_, w) = transition(&changed);
        assert!(step.check(&changed, &w).is_err());
    };
    reject(after.state.try_into().unwrap());
    for i in 28..STATE {
        let mut changed = start;
        changed[i] ^= 1;
        reject(changed);
    }
    for range in [8..12, 12..16, 33..41] {
        let mut changed = start;
        changed[range].fill(0);
        reject(changed);
    }
    let mut repeated = start;
    repeated.copy_within(8..12, 12);
    reject(repeated);
    for i in STATE..trace.len() {
        let mut bad = trace.clone();
        bad[i] ^= 1;
        assert!(step.check(&start, &bad).is_err());
    }
    let mut pair = start.repeat(2);
    join.check(&pair, &pair).unwrap();
    pair[STATE + 16] ^= 1;
    assert!(join.check(&pair, &pair).is_err());
}

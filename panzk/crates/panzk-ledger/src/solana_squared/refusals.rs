// SPDX-License-Identifier: AGPL-3.0-or-later
//! What refuses a run whose lane was changed, for the tests of the pools' books.
use crate::sem_vm::{SemBinPcsPolicy, SemExecution, SemProveOptions, SemVmError, SemVmProgram};
use dsig_binfield::{BinTarget, Destination};
use dsig_slab::intmul::mul_u64_to_u128;

/// Lane `i` of region `k` of `exec` is not the run's. What refuses it: a row of its own; a product of it, which the multiplier's run takes
/// from the lane (`Dsig.Spine.IntMulSound`); or, where every row and product holds, the coprocessor of the receiver that refuses a proof of
/// the table. Rows and products are asked of the lane and not of the prover, for the honest prover stops at a wrong one by itself, and
/// somebody else's would not. That it stops anywhere else is a failure of the test.
pub(super) fn refused_by(book: &SemVmProgram, exec: &SemExecution, k: usize, i: usize) -> String {
    let r = &book.regions()[k];
    let words = r.jit.eval_1_vec(&exec.region_lane_inputs[k][i]);
    if !r.system.eval_check(&words) {
        return "its rows".into();
    }
    if r.muls.iter().any(|m| mul_u64_to_u128(words[m.a_word], words[m.b_word]) != u128::from(words[m.hi_word]) << 64 | u128::from(words[m.lo_word])) {
        return "its products".into();
    }
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Offchain);
    let proof = book.prove(exec, &SemProveOptions::new(policy, [8; 32])).unwrap_or_else(|e| panic!("lane {i} of region {k}: the prover stopped: {e:?}"));
    match book.verify(&exec.statement, &proof, &policy) {
        Ok(()) => panic!("lane {i} of region {k} was accepted"),
        Err(SemVmError::Rejected { coprocessor, .. }) => coprocessor,
        Err(e) => panic!("lane {i} of region {k}: refused before the coprocessors: {e:?}"),
    }
}

//! `GF(2^320)` field rows in `sem_vm` regions (`dsig-v2/notes/recursion.md` section 8.1, stage 1).
//!
//! The Lean-authored `sumcheck_rounds` book checks `k` degree-2 sum-check rounds, one lane of its
//! region per round, by self-calls. A round's record holds `claim, p(0), p(X), r`; the region
//! computes `p(r)` in two field rows (its products by the constants `K1`, `K2` are coefficients of
//! a linear form) and traps when it is not the next record's claim. The field rows are proved by
//! `SimdBinExtMulCo` on the region's own segment.

use dsig_binfield::{BinExt, BinTarget, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::reduce_round;
use panzk_zkvm::sem_vm::{SemExecution, SemOutcome, SemVmError, SemVmProgram};

fn rand_ext(rng: &mut XofRng) -> BinExt {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

fn limbs(x: BinExt) -> [u64; 5] {
    x.0.map(|l| l.0)
}

/// `k` honest rounds: record `i` at cell `16 i` is `claim_i, p_i(0), p_i(X), r_i` (twenty words),
/// with `claim_{i+1} = p_i(r_i)` as the verifier computes it (`reduce_round`); record `k` holds
/// the final claim.
fn rounds_arena(k: usize, seed: u8) -> Vec<u64> {
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut words = vec![0u64; 32 * (k + 1)];
    let mut claim = rand_ext(&mut rng);
    for i in 0..k {
        let (p0, p2, r) = (rand_ext(&mut rng), rand_ext(&mut rng), rand_ext(&mut rng));
        for (j, v) in [claim, p0, p2, r].into_iter().enumerate() {
            words[32 * i + 5 * j..32 * i + 5 * j + 5].copy_from_slice(&limbs(v));
        }
        claim = reduce_round(claim, &[p0, p2], 2, r).unwrap();
    }
    words[32 * k..32 * k + 5].copy_from_slice(&limbs(claim));
    words
}

fn run(prog: &SemVmProgram, k: usize, arena: Vec<u64>) -> SemExecution {
    prog.execute(0, 0, k as u64, k as u64 + 4, [0; 4], arena).unwrap()
}

#[test]
fn field_rows_sumcheck_rounds_native() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let r = &prog.regions[0];
    let fb = r.field.as_ref().expect("the round region has a field system");
    assert_eq!((fb.slot_base, fb.system.slot_vars, fb.system.num_rows(), r.system.word_count), (64, 3, 2, 128));

    let k = 8;
    let exec = run(&prog, k, rounds_arena(k, 1));
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec.activation_counts, vec![k]);

    // A round whose `p(X)` is changed no longer reduces to the next claim: that lane traps.
    let mut bad = rounds_arena(k, 1);
    bad[32 * 3 + 10] ^= 1 << 17;
    assert_eq!(run(&prog, k, bad).statement.outcome, SemOutcome::Trap);
    // Calls nest as deep as the rounds: the executor keeps suspended lanes on its own stack.
    let deep = 1 << 14;
    let exec = run(&prog, deep, rounds_arena(deep, 1));
    assert_eq!((exec.statement.outcome, exec.activation_counts.clone()), (SemOutcome::Ok, vec![deep]));
    // So does a wrong final claim.
    let mut bad = rounds_arena(k, 1);
    bad[32 * k + 4] ^= 1;
    assert_eq!(run(&prog, k, bad).statement.outcome, SemOutcome::Trap);
}

#[test]
fn field_rows_round_trip_binpcs_and_akita() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let exec = run(&prog, 8, rounds_arena(8, 2));
    let p = prog.prove_binpcs(&exec, BinTarget::Classical128, [0x31; 32]).unwrap();
    assert_eq!(p.inner.fields.len(), 1);
    prog.verify_binpcs(&exec.statement, BinTarget::Classical128, &p).unwrap();
    let a = prog.prove_akita(&exec, [0x32; 32]).unwrap();
    prog.verify_akita(&exec.statement, &a).unwrap();
}

/// Prove a table with one bit of `word` of `lane` flipped, and return the coprocessor that rejects it.
fn rejected_by(prog: &SemVmProgram, exec: &SemExecution, lane: usize, word: usize, bit: usize) -> String {
    let mut tbl = prog.assemble_plain_table(exec, false).unwrap();
    tbl.flip_region_word_bit(&prog.regions[0], lane, word, bit);
    let p = prog.prove_plain_table_binpcs(&exec.statement, tbl, BinTarget::Classical128, [0x33; 32]).unwrap();
    match prog.verify_binpcs(&exec.statement, BinTarget::Classical128, &p) {
        Err(SemVmError::Rejected { coprocessor, .. }) => coprocessor,
        other => panic!("forged lane accepted or refused elsewhere: {other:?}"),
    }
}

#[test]
fn field_rows_refuse_forgeries() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let exec = run(&prog, 8, rounds_arena(8, 3));
    let base = prog.regions[0].field.as_ref().unwrap().slot_base;
    let slot = |s: usize, k: usize| base + 8 * s + k;
    // Slots in order: claim, p(X) + p(0), r, K1 claim, K2 (p(X) + p(0)), m, y. The product
    // `K1 claim` feeds only field rows: a wrong product is refused by the field coprocessor.
    assert_eq!(rejected_by(&prog, &exec, 2, slot(3, 1), 40), "field");
    // A nonzero tail word of a slot is refused by the field coprocessor's tail check.
    assert_eq!(rejected_by(&prog, &exec, 5, slot(3, 5), 0), "field");
    // `r`'s limbs were read from words: changing the slot's words after the field rows used them
    // breaks the word rows that pin them.
    assert_eq!(rejected_by(&prog, &exec, 1, slot(2, 0), 9), "regions");
}

#[test]
fn field_rows_refused_in_hiding_mode() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let exec = run(&prog, 4, rounds_arena(4, 4));
    assert!(matches!(
        prog.prove_zk(&exec, BinZkProfile::Standard128, [0x34; 32]),
        Err(SemVmError::InvalidProgram(_))
    ));
}

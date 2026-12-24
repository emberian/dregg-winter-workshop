//! `GF(2^320)` field rows in `sem_vm` regions (`dsig-v2/notes/recursion.md` section 8.1, stage 1).
//!
//! The Lean-authored `sumcheck_rounds` book checks `k` degree-2 sum-check rounds, one lane of its
//! region per round, by self-calls. A round's record holds `claim, p(0), p(X), r`; the region
//! computes `p(r)` in two field rows (its products by the constants `K1`, `K2` are coefficients of
//! a linear form) and traps when it is not the next record's claim. The field rows are proved by
//! `SimdBinExtMulCo` on the region's own segment.

use dsig_binfield::{BinExt, BinExt192, BinTarget, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::reduce_round;
use panzk_zkvm::sem_vm::{SemExecution, SemOutcome, SemVmBinPcsProof, SemVmError, SemVmProgram, SemOuterLabPolicy, SemBinPcsPolicy, SemHidingPolicy, SemProveInput, SemProveOptions};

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
    let r = &prog.regions()[0];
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
fn field_rows_round_trip_binpcs_and_outerlab() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let exec = run(&prog, 8, rounds_arena(8, 2));
    let p = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x31; 32])).unwrap();
    assert_eq!(p.inner.fields.len(), 1);
    prog.verify(&exec.statement, &p, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
    let a = prog.prove(&exec, &SemProveOptions::new(SemOuterLabPolicy::new(BinTarget::Everyday80), [0x32; 32])).unwrap();
    prog.verify(&exec.statement, &a, &SemOuterLabPolicy::new(BinTarget::Everyday80)).unwrap();
}

/// The same rows over `GF(2^192)`. The rounds multiply values of degree below three in `Y` (the
/// first challenge has three limbs and the first claim one, the later challenges one), where the two
/// fields' products agree: the proof verifies. A changed product, and rounds over all of
/// `GF(2^320)`, are refused by the field rows.
#[test]
fn field_rows_over_gf192() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let policy = || SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain).over::<BinExt192>();
    let mut rng = XofRng::from_seed([0x92; 32]);
    let k = 8;
    let mut value = |limbs: usize| BinExt(core::array::from_fn(|l| if l < limbs { GF2_64(rng.next_u64()) } else { GF2_64(0) }));
    let mut words = vec![0u64; 32 * (k + 1)];
    let mut claim = value(1);
    for i in 0..k {
        let (p0, p2, r) = (value(1), value(1), value(if i == 0 { 3 } else { 1 }));
        for (j, v) in [claim, p0, p2, r].into_iter().enumerate() {
            words[32 * i + 5 * j..32 * i + 5 * j + 5].copy_from_slice(&limbs(v));
        }
        claim = reduce_round(claim, &[p0, p2], 2, r).unwrap();
        assert!(claim.0[4] != GF2_64(0), "the claims fill a slot");
    }
    words[32 * k..32 * k + 5].copy_from_slice(&limbs(claim));
    let exec = run(&prog, k, words);
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    let p = prog.prove(&exec, &SemProveOptions::new(policy(), [0x34; 32])).unwrap();
    let p = SemVmBinPcsProof::<BinExt192>::decode(&p.to_bytes()).unwrap();
    assert_eq!(p.inner.fields.len(), 1);
    prog.verify(&exec.statement, &p, &policy()).unwrap();

    let refused = |input: SemProveInput<'_>| {
        let p = prog.prove(input, &SemProveOptions::new(policy(), [0x35; 32])).unwrap();
        matches!(prog.verify(&exec.statement, &p, &policy()), Err(SemVmError::Rejected { coprocessor, .. }) if coprocessor == "field")
    };
    let mut table = prog.assemble_plain_table(&exec, false).unwrap();
    let base = prog.regions()[0].field.as_ref().unwrap().slot_base;
    table.flip_region_word_bit(&prog.regions()[0], 2, base + 8 * 3 + 1, 40);
    assert!(refused(SemProveInput::PlainTable { statement: &exec.statement, table }), "a changed product");
    let wide = run(&prog, k, rounds_arena(k, 4));
    let p = prog.prove(&wide, &SemProveOptions::new(policy(), [0x36; 32])).unwrap();
    let out = prog.verify(&wide.statement, &p, &policy());
    assert!(matches!(&out, Err(SemVmError::Rejected { coprocessor, .. }) if coprocessor == "field"), "{out:?}");
}

/// A run of the book of dynamic calls, two of whose handlers do arithmetic, one of them a product of integers.
fn dispatch() -> (SemVmProgram, SemExecution) {
    let prog = SemVmProgram::embedded_dynamic_dispatch_book().unwrap();
    // Cells: none, the calls `(handler, argument)` and the list of them.
    let arena = vec![0, 0, 2, 0x1_0000_0003, 1, 0, 1, 55, 3, 2];
    let exec = prog.execute(0, 0x9999_AAAA, 4, 50, [3, 4, 5, 6], arena).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    (prog, exec)
}

/// Integer products over `GF(2^192)`: the proof, sent through its bytes, verifies, and the multiplier's verifier refuses a table in which
/// any word of a product's row is changed.
#[test]
fn integer_products_over_gf192() {
    let (prog, exec) = dispatch();
    let policy = || SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain).over::<BinExt192>();
    let p = prog.prove(&exec, &SemProveOptions::new(policy(), [0x37; 32])).unwrap();
    let p = SemVmBinPcsProof::<BinExt192>::decode(&p.to_bytes()).unwrap();
    assert!(p.inner.intmul.is_some());
    prog.verify(&exec.statement, &p, &policy()).unwrap();

    let table = prog.assemble_plain_table(&exec, false).unwrap();
    let rows = table.layout.word_range(table.layout.id("intmul").unwrap());
    let row = rows.clone().step_by(4).find(|r| table.words[*r] != 0 && table.words[r + 1] != 0).expect("a product of two values");
    for (k, bit) in [(0, 0), (1, 33), (2, 7), (3, 63)] {
        let mut table = prog.assemble_plain_table(&exec, false).unwrap();
        table.words[row + k] ^= 1 << bit;
        // With debug assertions the multiplier's prover runs its verifier, which refuses the rows there.
        let refused = match prog.prove(SemProveInput::PlainTable { statement: &exec.statement, table }, &SemProveOptions::new(policy(), [0x38; 32])) {
            Ok(p) => matches!(prog.verify(&exec.statement, &p, &policy()), Err(SemVmError::Rejected { coprocessor, .. }) if coprocessor == "intmul"),
            Err(e) => matches!(&e, SemVmError::Prove(why) if why == "intmul: Coprocessor(Rejected)"),
        };
        assert!(refused, "word {k}");
    }
}

/// Prove a table with one bit of `word` of `lane` flipped, and return the coprocessor that rejects it.
fn rejected_by(prog: &SemVmProgram, exec: &SemExecution, lane: usize, word: usize, bit: usize) -> String {
    let mut tbl = prog.assemble_plain_table(exec, false).unwrap();
    tbl.flip_region_word_bit(&prog.regions()[0], lane, word, bit);
    let p = prog.prove(SemProveInput::PlainTable { statement: &exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x33; 32])).unwrap();
    match prog.verify(&exec.statement, &p, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)) {
        Err(SemVmError::Rejected { coprocessor, .. }) => coprocessor,
        other => panic!("forged lane accepted or refused elsewhere: {other:?}"),
    }
}

#[test]
fn field_rows_refuse_forgeries() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let exec = run(&prog, 8, rounds_arena(8, 3));
    let base = prog.regions()[0].field.as_ref().unwrap().slot_base;
    let slot = |s: usize, k: usize| base + 8 * s + k;
    // Slots in order: claim, p(X) + p(0), r, K1 claim, K2 (p(X) + p(0)), m, y. The product
    // `K1 claim` feeds only field rows: a wrong product is refused by the field coprocessor.
    assert_eq!(rejected_by(&prog, &exec, 2, slot(3, 1), 40), "field");
    // A slot's tail words are in no part of the lane's layout: a table with one set has no
    // commitment (`words_outside_a_lanes_parts_have_no_commitment`).
    assert!(commit_refuses(&prog, &exec, 0, 5, slot(3, 5), 0));
    // `r`'s limbs were read from words: changing the slot's words after the field rows used them
    // breaks the word rows that pin them.
    assert_eq!(rejected_by(&prog, &exec, 1, slot(2, 0), 9), "regions");
}

/// The cuts of region `k`'s two ranges in a table's layout: the body's words and the slots.
fn cuts(prog: &SemVmProgram, tbl: &panzk_zkvm::sem_vm::SemPlainTable, k: usize) -> (usize, usize) {
    let parts = tbl.layout.parts(tbl.region_seg(k).unwrap());
    let fb = prog.regions()[k].field.as_ref().unwrap();
    assert!(parts.len() == 2 && fb.system.slot_vars > 0);
    (parts[0][0].live, parts[1][1].live)
}

/// Whether the table with one bit of `word` of `lane` of region `k` flipped has no commitment.
fn commit_refuses(prog: &SemVmProgram, exec: &SemExecution, k: usize, lane: usize, word: usize, bit: usize) -> bool {
    let mut tbl = prog.assemble_plain_table(exec, false).unwrap();
    tbl.flip_region_word_bit(&prog.regions()[k], lane, word, bit);
    let refused = prog.prove(SemProveInput::PlainTable { statement: &exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x33; 32]));
    matches!(&refused, Err(SemVmError::Prove(e)) if e.contains("Padding"))
}

/// The words of a field region's lane outside its two parts (the gap between the body's cut and
/// the slot block, a slot's three tail words, the slots past the cut) are not committed: a table
/// with a bit set there has no commitment, in a live lane or a padding lane. A word inside a cut
/// that nothing names is committed and free: the table with it set proves and verifies.
#[test]
fn words_outside_a_lanes_parts_have_no_commitment() {
    let rounds = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let butterfly = SemVmProgram::embedded_fc_butterfly_rows().unwrap();
    let runs = [
        (&rounds, run(&rounds, 5, rounds_arena(5, 6))),
        (&butterfly, butterfly.execute(0, 6, 0x0123_4567_89ab_cdef, 1 << 40, [0; 4], vec![]).unwrap()),
    ];
    let (mut gaps, mut free) = (0, 0);
    for (prog, exec) in &runs {
        for (k, r) in prog.regions().iter().enumerate() {
            let Some(fb) = &r.field else { continue };
            if exec.activation_counts[k] == 0 {
                continue;
            }
            let (base, slots) = (fb.slot_base, fb.system.num_slots());
            let (body, live) = cuts(prog, &prog.assemble_plain_table(exec, false).unwrap(), k);
            let last = (1usize << exec.activation_counts[k].next_power_of_two().trailing_zeros()) - 1;
            for lane in [0, last] {
                assert!(commit_refuses(prog, exec, k, lane, base + 5, 9), "{}: a tail word, lane {lane}", r.name);
                assert!(commit_refuses(prog, exec, k, lane, base + 8 * (live - 1) + 7, 63), "{}: the last live slot's tail", r.name);
                if body < base {
                    gaps += 1;
                    assert!(commit_refuses(prog, exec, k, lane, body, 3), "{}: the first word of the gap", r.name);
                    assert!(commit_refuses(prog, exec, k, lane, base - 1, 0), "{}: the last word of the gap", r.name);
                }
                if live < slots {
                    gaps += 1;
                    assert!(commit_refuses(prog, exec, k, lane, base + 8 * live, 1), "{}: the first slot past the cut", r.name);
                    assert!(commit_refuses(prog, exec, k, lane, base + 8 * (slots - 1) + 4, 1), "{}: the last slot", r.name);
                }
            }
            if fb.body_words < body {
                free += 1;
                let mut tbl = prog.assemble_plain_table(exec, false).unwrap();
                tbl.flip_region_word_bit(r, 0, fb.body_words, 5);
                let p = prog.prove(SemProveInput::PlainTable { statement: &exec.statement, table: tbl }, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain), [0x35; 32])).unwrap();
                prog.verify(&exec.statement, &p, &SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();
            }
        }
    }
    assert!(gaps + free > 0, "one of the books has a lane with a gap, an unused slot or a free word");
    println!("gap checks {gaps}, free words checked {free}");
}

/// A region with field rows commits its body and the limbs of its live slots, in its activations
/// and one padding lane, and nothing of the rest of its lanes (`structure.md`, section 4.5). The
/// ranges are the ones Lean's compiler lays out (`SemReg.compile`: the body ends at `ret0`, and the
/// slot block is the first aligned block past it).
#[test]
fn field_lanes_commit_their_body_and_their_live_limbs() {
    let rounds = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let butterfly = SemVmProgram::embedded_fc_butterfly_rows().unwrap();
    let runs = [
        (&rounds, run(&rounds, 5, rounds_arena(5, 6))),
        (&butterfly, butterfly.execute(0, 6, 0x0123_4567_89ab_cdef, 1 << 40, [0; 4], vec![]).unwrap()),
    ];
    for (prog, exec) in &runs {
        let tbl = prog.assemble_plain_table(exec, false).unwrap();
        let mut field_regions = 0;
        for (k, r) in prog.regions().iter().enumerate() {
            let (Some(fb), Some(seg)) = (&r.field, tbl.region_seg(k)) else { continue };
            field_regions += 1;
            let block = 8 * fb.system.num_slots();
            assert_eq!(fb.body_words, r.ret0_word + 1, "{}", r.name);
            assert_eq!((fb.slot_base, r.system.word_count), (fb.body_words.next_multiple_of(block), fb.slot_base + block), "{}", r.name);
            // Each range is cut where some number of binary digits cuts it: it holds the live
            // range and stays inside the lane's body and the slot block. A cut of two digits
            // commits under a third more than the range.
            let (body, live) = cuts(prog, &tbl, k);
            let digits = 1..=usize::BITS as usize;
            assert!(digits.clone().any(|d| fb.committed_ranges(d).0 == body) && digits.clone().any(|d| fb.committed_ranges(d).1 == live), "{}", r.name);
            let (exact, coarse, coarsest) = (fb.committed_ranges(usize::MAX), fb.committed_ranges(2), fb.committed_ranges(1));
            assert_eq!(exact, (fb.body_words, fb.live_slots), "{}", r.name);
            assert!(exact.0 <= body && body <= coarsest.0 && coarsest.0 <= fb.slot_base, "{}", r.name);
            assert!(exact.1 <= live && live <= coarsest.1 && coarsest.1 <= fb.system.num_slots(), "{}", r.name);
            assert!(3 * coarse.0 < 4 * exact.0 + 3 && 3 * coarse.1 < 4 * exact.1 + 3, "{}", r.name);
            // The lanes are the activations up to a cut, and one padding lane unless the cut is
            // every lane.
            let lanes = if tbl.shape.region_lane_vars[k] == Some(0) {
                1
            } else {
                let cut = *tbl.layout.parts(seg)[0].last().unwrap();
                assert!(exec.activation_counts[k] <= cut.live && tbl.layout.parts(seg)[1].last() == Some(&cut), "{}", r.name);
                if cut.live == 1 << cut.vars { cut.live } else { cut.live + 1 }
            };
            assert_eq!(tbl.layout.segment_data_bits(seg), 64 * (body + 5 * live) * lanes, "{}", r.name);
            assert!(tbl.layout.segment_data_bits(seg) < 64 * r.system.word_count * lanes, "{}", r.name);
        }
        assert!(field_regions > 0);
    }
}

#[test]
fn field_rows_prove_verify_and_refuse_tamper_in_hiding_mode() {
    let prog = SemVmProgram::embedded_sumcheck_rounds().unwrap();
    let exec = run(&prog, 4, rounds_arena(4, 4));
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let proof = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x34 ^ profile.id(); 32])).unwrap();
        assert_eq!(proof.fields.len(), 1);
        prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).unwrap();

        let mut bad_fin = proof.clone();
        bad_fin.fields[0].tamper_for_test(|inner, _, _, _| inner.finals[0] += BinExt::ONE);
        assert!(prog.verify(&exec.statement, &bad_fin, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());

        let mut bad_prod = proof;
        bad_prod.fields[0].tamper_for_test(|_, _, _, opened| opened[0] += BinExt::ONE);
        assert!(prog.verify(&exec.statement, &bad_prod, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain)).is_err());
    }

    // Field rows + adjacent loop together in hiding mode (`SimdBinExtMulCo` + `AdjacentLinkCo`).
    let adj = SemVmProgram::embedded_sumcheck_rounds_adjacent().unwrap();
    let exec_adj = run(&adj, 4, rounds_arena(4, 5));
    let proof_adj = adj.prove(&exec_adj, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain), [0x35; 32])).unwrap();
    assert_eq!(proof_adj.fields.len(), 1);
    assert!(proof_adj.adjacent.is_some());
    adj.verify(&exec_adj.statement, &proof_adj, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).unwrap();

    let mut bad_adj = proof_adj;
    bad_adj.adjacent.as_mut().unwrap().tamper_for_test(|inner, _, _, _| inner.groups[0].shift_vals[0] += BinExt::ONE);
    assert!(adj.verify(&exec_adj.statement, &bad_adj, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain)).is_err());
}

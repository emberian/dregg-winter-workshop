//! Shipped-plan 1-shot `BankRow` two-witness exact wire-byte equality test
//! (`Dsig.Crypto.UniformBankRow` + `Dsig.Crypto.UniformShippedBridge`).

use dsig_binfield::pcs::{self, BinCommitment, BinProverState, BoundStatement, FiberWire};
use dsig_binfield::pcs::uniform::{UniformError, UniformPlan, UniformShiftSolver};
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinExt, BinExt192, BinTarget, BinTranscript, BinZkProfile, ChallengeField, GF2_64};
use dsig_field::rng::XofRng;

use crate::claim_batch::{
    claim_batch_clear_rounds_at, prove_claim_batch_hidden, verify_claim_batch_hidden,
};
use crate::hidden::{Coprocessor, HiddenProof, LABEL_PRODUCTS, Recorder, Tx};
use crate::layout::{Axis, Layout};
use crate::wiring::Wiring;
use crate::word_ops::{ShiftOp, WordAndCo, WordLin, WordSystem};
use crate::zk::{LABEL_RUN, bind_uniform_statement, cop_mask_slots, fold_bank_queries};

const LABEL_STATEMENT: &[u8] = b"dsig-spine/zk/statement";
const LABEL_ROOTS: &[u8] = b"dsig-spine/zk/roots";

fn rand_ext<E: ChallengeField>(rng: &mut XofRng) -> E {
    let mut x = E::ZERO;
    for w in x.words_mut() {
        *w = GF2_64(rng.next_u64());
    }
    x
}

fn commit_coset(plan: &UniformPlan, table: &[u64]) -> (BinCommitment, BinProverState) {
    let code_order = dsig_field::arena::map(table.len(), 1 << 14, |c| GF2_64(table[plan.table_index(c)]));
    pcs::commit_owned(&plan.params, code_order)
}

fn toy_word_and_wiring() -> (WordSystem, [u64; 5], [u64; 5]) {
    let mut sys = WordSystem::new(5);
    let lin = |terms: Vec<(usize, ShiftOp)>| WordLin { terms, constant: 0 };
    sys.push_lin(&lin(vec![(0, ShiftOp::Id)]), &lin(vec![(1, ShiftOp::Id)]), &lin(vec![(2, ShiftOp::Id)]));
    sys.push_lin(
        &lin(vec![(0, ShiftOp::Id)]),
        &lin(vec![(0, ShiftOp::Id)]),
        &lin(vec![(1, ShiftOp::Id), (2, ShiftOp::Id), (3, ShiftOp::Id)]),
    );
    sys.push_lin(
        &lin(vec![(0, ShiftOp::Id)]),
        &lin(vec![(0, ShiftOp::Id)]),
        &lin(vec![(1, ShiftOp::Id), (4, ShiftOp::Id)]),
    );
    let (a0, a1) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_CAFE_BABE_1111u64);
    let wa = [a0, a1, a0 & a1, a0 | a1, a0 ^ a1];
    let b0 = a0 | a1;
    let b1 = 0x0F00_4200_1200_1111u64 & b0;
    let wb = [b0, b1, b0 & b1, b0 | b1, b0 ^ b1];
    assert_eq!(wa[3], wb[3]);
    assert_ne!(wa, wb);
    assert!(sys.eval_check(&wa));
    assert!(sys.eval_check(&wb));
    (sys, wa, wb)
}

/// Runs two distinct valid witnesses through the real `ZkSlabProver` coprocessors,
/// `prove_claim_batch_hidden`, `fold_bank_queries`, and `UniformPlan::open_hidden_batch_encoded`
/// on shipped plans (`for_slab_128(19, Qrom128)` under `Standard128`, `for_slab_128(18, Classical128)`
/// with tight `pad_null = 5`, Everyday80 Chain and the Common128 machine spend schedule).
/// Constructs witness B's tape
/// using the exact 1-shot `initBatch` + per-bank-row `BankRow` shift (strictly zero on
/// every data-piece row `B_rows <= u < rows - J`), and verifies:
///   1. `batchEvalGo(initBatch, cop_rhs, r_batch) == 0` (`batchEvalGo_initBatch`),
///   2. `u_ker` is identically zero on every data-piece row (`bankRow_shift_off_data`),
///   3. all `2 * bit_vars` clear rounds of `z' = d0_full ^ d1_full ^ u_ker` vanish (`bankRow_all_rounds_zero`),
///   4. the paired hidden and batch proofs and all algebraic opening bytes agree. Stage-0
///      authentication (root, siblings and, on the machine, the canopy) differs. Check full
///      fibers on every plan and reduced fibers on the single-stage merged plans.
#[test]
fn shipped_for_slab_128_bank_row_two_witness_exact_transcript_equality() {
    let cases: Vec<(&str, BinZkProfile, UniformPlan)> = vec![
        (
            "for_slab_128(19, Qrom128)",
            BinZkProfile::Standard128,
            UniformPlan::for_slab_128(19, BinTarget::Qrom128).unwrap(),
        ),
        (
            "for_slab_128(18, Classical128) [tight pad_null=5]",
            BinZkProfile::Standard128,
            UniformPlan::for_slab_128(18, BinTarget::Classical128).unwrap(),
        ),
        (
            "Everyday80 Chain hiding row",
            BinZkProfile::Everyday80,
            {
                let r = dsig_binfield::pcs_plan::hiding_plans(19, BinTarget::Everyday80, Destination::Chain)
                    .next()
                    .unwrap();
                let p = pcs::BinPcsParams::new_with_schedule(
                    r.bit_vars, r.log_inv_rate, r.folds.to_vec(), r.final_vars, r.target, r.pow_bits,
                ).unwrap();
                UniformPlan::from_params(p, dsig_binfield::pcs::uniform::MIN_UNIFORM_ROWS_128).unwrap()
            },
        ),
    ];

    for (label, profile, plan) in cases {
        paired::<BinExt>(label, profile, plan);
    }

    let row = dsig_binfield::pcs_plan::hiding_plans(21, BinTarget::Common128, Destination::Chain)
        .find(|r| r.folds == [6, 2]).expect("the selected machine spend schedule");
    let params = pcs::BinPcsParams::from_row(row).unwrap().with_encoding(pcs::OpeningEncoding::CanopyPaths);
    let machine = UniformPlan::from_params(params, pcs::uniform::MIN_UNIFORM_ROWS_128).unwrap();
    paired::<BinExt192>("Common128 machine spend schedule", BinZkProfile::Common128, machine);

    fn paired<E: crate::intmul::MulField>(label: &str, profile: BinZkProfile, plan: UniformPlan) {
        let canopy = plan.params.encoding == pcs::OpeningEncoding::CanopyPaths;
        let (sys, wa, wb) = toy_word_and_wiring();
        let layout = Layout::tiled(&[("w", &[Axis::zero(3, 5)]), ("pad", &[Axis::whole(1)])]).unwrap();
        let wseg = layout.id("w").unwrap();
        let co = WordAndCo::bound(&layout, "w", &sys).unwrap().over::<E>();
        let mut wiring = Wiring::default();
        wiring.fixed_words.push((layout.word_range(wseg).start + 3, wa[3]));
        let wiring = wiring.explicit().over::<E>();

        let mut data_a = vec![0u64; layout.words()];
        let mut data_b = vec![0u64; layout.words()];
        data_a[layout.word_range(wseg)][..5].copy_from_slice(&wa);
        data_b[layout.word_range(wseg)][..5].copy_from_slice(&wb);
        assert_ne!(data_a, data_b);

        let shape_co = co.hidden_shape(&layout);
        let shape_wr = wiring.hidden_shape(&layout);
        let shapes = vec![shape_co.mask_shape(), shape_wr.mask_shape()];
        // The word-system fixture is smaller than Pool5Spend. Leave the unused
        // masks unchanged so the first batch slot still straddles the spend's
        // two bank rows (word 447 in the first, words 448 and 449 in the next).
        let used = cop_mask_slots(&shapes);
        let cop_slots = if canopy { assert!(used <= 149); 149 } else { used };
        let nc = plan.params.bit_vars;
        let batch_slots = 2 * nc;
        let total_slots = cop_slots + batch_slots;
        let bank_words = total_slots * E::WORDS;
        let row_bits = plan.row_bits();
        let row_len = 1usize << row_bits;
        let rows = plan.rows();
        let data_rows = rows - plan.uniform_rows;
        let reserved = layout
            .place_with_reserved(nc, &plan.reserved_blocks(), bank_words, row_len)
            .expect("shipped plan holds layout and bank");
        let n_words = reserved.committed_words();
        let b_rows = reserved
            .bank_ranges()
            .iter()
            .map(|r| (r.end - 1) / row_len + 1)
            .max()
            .unwrap_or(0);
        assert!(b_rows >= 1 && b_rows < data_rows, "{label}: 1 <= b_rows < data_rows");

        if canopy {
            assert_eq!((bank_words, b_rows), (573, 2));
            assert_eq!(reserved.bank_word_index(447) / row_len, 0);
            assert_eq!(reserved.bank_word_index(448) / row_len, 1);
        }

        let base_co = 0usize;
        let base_wr = shape_co.slots();
        let base_batch = cop_slots;
        let run_co_prover = |data: &[u64], bank: &[E], t: &mut BinTranscript| {
            let bits = crate::slab::Bits { layout: &layout, words: data };
            let mut rng_c = XofRng::from_seed([0; 32]);
            t.absorb_word(LABEL_RUN, 0);
            let mut rep0 = t.clone();
            let pads0 = &bank[base_co..base_co + shape_co.slots()];
            let mut sent0 = Vec::with_capacity(shape_co.sends);
            let mut tx0 = Tx::recording(t, &pads0[..shape_co.sends], &mut sent0);
            let (inner0, _) = co.prove_in(&bits, &mut rng_c, &mut tx0).unwrap();
            let mut rec0 = Recorder::prover(base_co, shape_co, pads0);
            let hid0 = co.verify_in(&layout, &inner0, &mut rec0, &mut rep0).unwrap();
            let ((p0, c0, o0), q0) = rec0.seal_prover(t).unwrap();
            let hp0 = HiddenProof { inner: inner0, products: p0, cross: c0, opened: o0 };

            t.absorb_word(LABEL_RUN, 1);
            let mut rep1 = t.clone();
            let pads1 = &bank[base_wr..base_wr + shape_wr.slots()];
            let mut sent1 = Vec::with_capacity(shape_wr.sends);
            let mut tx1 = Tx::recording(t, &pads1[..shape_wr.sends], &mut sent1);
            let (inner1, _) = wiring.prove_in(&bits, &mut rng_c, &mut tx1).unwrap();
            let mut rec1 = Recorder::prover(base_wr, shape_wr, pads1);
            let hid1 = wiring.verify_in(&layout, &inner1, &mut rec1, &mut rep1).unwrap();
            let ((p1, c1, o1), q1) = rec1.seal_prover(t).unwrap();
            let hp1 = HiddenProof { inner: inner1, products: p1, cross: c1, opened: o1 };

            let mut claims = hid0;
            claims.extend(hid1);
            let mut qs = q0;
            qs.extend(q1);
            (hp0, hp1, claims, qs, [sent0, sent1])
        };

        // At this fixed seed the square micro-plan rejects two draws. Keep
        // both rejection and acceptance in the regression.
        let expect_first_try = plan.params.bit_vars != 18;
        let mut rng = XofRng::from_seed([0xA7; 32]);
        let (bank_a, table_a, bound_a, t_post_root, hp0_a, hp1_a, claims_a, queries_a, sent_a,
             t_before_batch, batch_a, r_batch, word_claim_a, eval_a, coins, pcs_a, pcs_a_red) = {
            let mut found = None;
            for attempt in 1..=32usize {
                let bank_a: Vec<E> = (0..total_slots).map(|_| rand_ext(&mut rng)).collect();
                let mut table_a = vec![0u64; n_words];
                reserved.fill_committed_table(&data_a, &bank_a, &mut table_a).unwrap();
                for (s, len) in plan.reserved_blocks() {
                    for w in &mut table_a[s..s + len] {
                        *w = rng.next_u64();
                    }
                }
                let (comm_a, pcs_state_a) = commit_coset(&plan, &table_a);
                let mut t_a = BinTranscript::new(b"shipped-bank-row-hvzk");
                let bound_a = bind_uniform_statement(
                    &mut t_a,
                    &plan,
                    &shapes,
                    total_slots,
                    b"shipped-stmt",
                    &layout,
                    profile,
                    &comm_a,
                );
                let t_post_root = t_a.clone();
                let (hp0_a, hp1_a, claims_a, mut queries_a, sent_a) = run_co_prover(&data_a, &bank_a, &mut t_a);
                let t_before_batch = t_a.clone();
                let (batch_a, r_batch, batch_q_a) =
                    prove_claim_batch_hidden(&reserved, &table_a, &claims_a, base_batch, &bank_a[base_batch..], &mut t_a).unwrap();
                if let Some(q) = batch_q_a {
                    queries_a.push(q);
                }
                let word_claim_a = fold_bank_queries(&reserved, total_slots, &queries_a, &mut t_a).unwrap();
                let eval_a = (r_batch.clone(), batch_a.value);
                let mut t_full = t_a.clone();
                match plan.open_hidden_batch_encoded(&bound_a, &pcs_state_a, &eval_a, word_claim_a.as_ref(), FiberWire::Full, &mut t_full) {
                    Ok(pcs_a) => {
                        assert_eq!(attempt == 1, expect_first_try, "{label}: unexpected retry behavior");
                        plan.verify_bound_encoded(&bound_a, &comm_a, core::slice::from_ref(&eval_a),
                            word_claim_a.as_ref(), &pcs_a, FiberWire::Full, &mut t_a.clone())
                            .expect("witness A verifies on the full wire");
                        let mut t_red = t_a.clone();
                        let pcs_a_red = (!canopy).then(|| plan
                            .open_hidden_batch_encoded(&bound_a, &pcs_state_a, &eval_a, word_claim_a.as_ref(), FiberWire::Reduced, &mut t_red)
                            .expect("shipped open_hidden_batch_encoded (Reduced)"));
                        if let Some(reduced) = &pcs_a_red {
                            plan.verify_bound_encoded(&bound_a, &comm_a, core::slice::from_ref(&eval_a),
                                word_claim_a.as_ref(), reduced, FiberWire::Reduced, &mut t_a.clone())
                                .expect("witness A verifies on the reduced wire");
                        }
                        let mut t_coins = t_a.clone();
                        let (_, coins) = plan
                            .open_bound_with_coins(&bound_a, &pcs_state_a, core::slice::from_ref(&eval_a), word_claim_a.as_ref(), &mut t_coins)
                            .expect("open_bound_with_coins");
                        println!("{label}: opened on attempt {attempt}, b_rows={b_rows}, data_rows={data_rows}");
                        found = Some((bank_a, table_a, bound_a, t_post_root, hp0_a, hp1_a, claims_a, queries_a, sent_a,
                                      t_before_batch, batch_a, r_batch, word_claim_a, eval_a, coins, pcs_a, pcs_a_red));
                        break;
                    }
                    Err(UniformError::GeneralPosition) => {
                        assert!(!expect_first_try, "{label}: unexpected GeneralPosition retry on attempt {attempt}");
                    }
                    Err(e) => panic!("{label}: unexpected error {e:?}"),
                }
            }
            found.expect("shipped plan must open within 32 attempts")
        };
        let solver = UniformShiftSolver::new(&plan, core::slice::from_ref(&eval_a), word_claim_a.as_ref(), &coins)
            .expect("UniformShiftSolver");

        // Witness B coprocessor bank via `HiddenRun.rebankAll`.
        let mut bank_b = bank_a.clone();
        {
            let bits_b = crate::slab::Bits { layout: &layout, words: &data_b };
            let mut rng_c = XofRng::from_seed([0; 32]);
            let mut tb = t_post_root.clone();
            tb.absorb_word(LABEL_RUN, 0);
            let rep0 = tb.clone();
            let mut tx0 = Tx::explaining(&mut tb, &sent_a[0]);
            let (inner0_b, _) = co.prove_in(&bits_b, &mut rng_c, &mut tx0).unwrap();
            assert_eq!(&inner0_b, hp0_a.inner());
            let mut pads0 = tx0.explained_pads();
            pads0.resize(shape_co.slots(), E::ZERO);
            let factors = {
                let mut rec = Recorder::prover(base_co, shape_co, &pads0);
                co.verify_in(&layout, &inner0_b, &mut rec, &mut rep0.clone()).unwrap();
                rec.factor_values()
            };
            tb.absorb_ext(LABEL_PRODUCTS, hp0_a.products());
            tb.absorb_ext(LABEL_PRODUCTS, hp0_a.cross());
            let e = tb.challenge_field::<E>();
            tb.absorb_ext(b"dsig-spine/hidden/opened", hp0_a.opened());
            pads0.truncate(shape_co.sends);
            for (j, &(fa, fb)) in factors.iter().enumerate() {
                let alpha = hp0_a.opened()[j] + e * fa;
                pads0.extend([hp0_a.products()[j] + fa * fb, alpha, hp0_a.cross()[j] + alpha * fb]);
            }
            bank_b[base_co..base_co + shape_co.slots()].copy_from_slice(&pads0);

            tb.absorb_word(LABEL_RUN, 1);
            let mut tx1 = Tx::explaining(&mut tb, &sent_a[1]);
            let (inner1_b, _) = wiring.prove_in(&bits_b, &mut rng_c, &mut tx1).unwrap();
            assert_eq!(&inner1_b, hp1_a.inner());
            let pads1 = tx1.explained_pads();
            bank_b[base_wr..base_wr + shape_wr.slots()].copy_from_slice(&pads1);
        }

        let gammas: Vec<E> = {
            let mut tg = t_before_batch.clone();
            tg.absorb_count(b"dsig-slab/claim-batch/v1", claims_a.len());
            for (_, h) in &claims_a {
                tg.absorb_ext(b"dsig-slab/claim-batch/value", &[h.c]);
            }
            let gamma = tg.challenge_field::<E>();
            core::iter::successors(Some(E::ONE), |p| Some(*p * gamma))
                .take(claims_a.len())
                .collect()
        };
        let claim_pts: Vec<&[E]> = claims_a.iter().map(|(z, _)| z.as_slice()).collect();
        let make_non_uniform_delta = |bank_delta_batch: &[E]| -> Vec<u64> {
            let mut full_bank = bank_b.clone();
            for j in 0..batch_slots {
                full_bank[base_batch + j] = bank_a[base_batch + j] ^ bank_delta_batch[j];
            }
            let mut tb = vec![0u64; n_words];
            reserved.fill_committed_table(&data_b, &full_bank, &mut tb).unwrap();
            (0..n_words).map(|i| if plan.is_uniform(i) { 0 } else { table_a[i] ^ tb[i] }).collect()
        };
        let eval_q_batch = |delta: &[u64]| -> Vec<E> {
            let (rounds, _) = claim_batch_clear_rounds_at(&reserved, delta, &claim_pts, &gammas, &r_batch);
            rounds.into_iter().flatten().collect()
        };

        // Verify `hWu`: every bank query term of `fold_bank_queries` sits strictly outside
        // all `reserved_blocks()` (neither uniform rows nor data-row pad blocks).
        if let Some(ref wc) = word_claim_a {
            assert!(
                wc.terms.iter().all(|&(i, _)| !plan.is_uniform(i)),
                "{label}: WordClaim terms must avoid all reserved pad/uniform blocks (hWu)"
            );
        }
        // Step 1: exact `UniformShippedBridge.initBatch` at slot `2 * (nc - 1)` (zero division).
        let batch_q = queries_a.last().expect("batch query");
        let last_c0_coeff = batch_q
            .terms
            .iter()
            .find(|&&(s, _)| s == base_batch + 2 * (nc - 1))
            .map(|&(_, c)| c)
            .expect("last c0 slot present in batch_q");
        assert_eq!(last_c0_coeff, E::ONE, "{label}: last c0 slot has exact coefficient 1");
        let cop_rhs = batch_q
            .terms
            .iter()
            .filter(|&&(s, _)| s < base_batch)
            .fold(E::ZERO, |acc, &(s, c)| acc ^ (c * (bank_a[s] ^ bank_b[s])));
        let cop_claim_sum = claims_a
            .iter()
            .zip(&gammas)
            .fold(E::ZERO, |acc, ((_, h), &g)| {
                let h_delta = h.terms.iter().fold(E::ZERO, |a, &(s, c)| a ^ (c * (bank_a[s] ^ bank_b[s])));
                acc ^ (g * h_delta)
            });
        let top_prod = r_batch.iter().copied().fold(E::ONE, |acc, r| acc * r);
        assert_eq!(cop_rhs, cop_claim_sum * top_prod, "{label}: cop_rhs matches Lean copClaimSum * topRowFactor");
        let mut init_batch = vec![E::ZERO; batch_slots];
        init_batch[2 * (nc - 1)] = cop_rhs;
        let batch_eval_init = batch_q
            .terms
            .iter()
            .filter(|&&(s, _)| s >= base_batch)
            .fold(cop_rhs, |acc, &(s, c)| acc ^ (c * init_batch[s - base_batch]));
        assert_eq!(batch_eval_init, E::ZERO, "{label}: Lean initBatch cancels cop_rhs in batch_q");

        let delta_0 = make_non_uniform_delta(&init_batch);
        let u_0 = solver.explain_shift(&delta_0).expect("u_0");
        let d0_full: Vec<u64> = delta_0.iter().zip(&u_0).map(|(&a, &b)| a ^ b).collect();
        let delta_b_batch = eval_q_batch(&d0_full);

        let delta_1 = make_non_uniform_delta(&delta_b_batch);
        let u_1 = solver.explain_shift(&delta_1).expect("u_1");
        let d1_full: Vec<u64> = delta_1.iter().zip(&u_1).map(|(&a, &b)| a ^ b).collect();
        let z: Vec<u64> = d0_full.iter().zip(&d1_full).map(|(&a, &b)| a ^ b).collect();

        // Step 2: 1-shot per-bank-row `BankRow` solver (`UniformShippedBridge.bankRow_shift_off_data`),
        // touching ONLY bank rows `0..b_rows` and uniform rows `data_rows..rows` (zero on every data-piece row!).
        let pad_len = 1usize << plan.pad_bits;
        let mut u_ker = vec![0u64; n_words];
        for u in 0..b_rows {
            let row_target = dsig_binfield::poly::mle_eval_bits(
                &z[u * row_len..(u + 1) * row_len],
                &r_batch[..6 + row_bits],
            );
            let mut row_vecs = Vec::new();
            let mut basis: Vec<Option<(E, Vec<u64>)>> = vec![None; E::BITS];
            let mut rank = 0usize;
            let reduce_vec = |mut v: E, masks: &mut [u64], basis: &[Option<(E, Vec<u64>)>]| -> Option<(usize, E)> {
                while let Some(pos) = v.words().iter().enumerate().find_map(|(i, w)| {
                    (w.0 != 0).then(|| i * 64 + w.0.trailing_zeros() as usize)
                }) {
                    if let Some((bv, bm)) = &basis[pos] {
                        v ^= *bv;
                        for (a, &b) in masks.iter_mut().zip(bm) {
                            *a ^= b;
                        }
                    } else {
                        return Some((pos, v));
                    }
                }
                None
            };
            // Project a unit pad word onto the opening kernel by adding its
            // compensating shift. Only lift columns of this bank row, and
            // stop once they span E. No dependence on the ordering of a basis
            // covering every data row, or an arbitrary cap on its length.
            for y in (0..pad_len).rev() {
                let mut unit = vec![0u64; n_words];
                unit[u * row_len + y] = 1;
                let mut kv = solver.explain_shift(&unit).expect("pad projection");
                kv[u * row_len + y] ^= 1;
                let ki = row_vecs.len();
                for bit in 0..64u32 {
                    let scale = GF2_64(1u64 << bit);
                    let row_scaled: Vec<u64> = kv[u * row_len..(u + 1) * row_len]
                        .iter()
                        .map(|&w| if w == 0 { 0 } else { (GF2_64(w) * scale).0 })
                        .collect();
                    let val = dsig_binfield::poly::mle_eval_bits(&row_scaled, &r_batch[..6 + row_bits]);
                    let mut m = vec![0u64; pad_len];
                    m[ki] = scale.0;
                    if let Some((pos, v)) = reduce_vec(val, &mut m, &basis) {
                        basis[pos] = Some((v, m));
                        rank += 1;
                    }
                }
                row_vecs.push(kv);
                if rank == E::BITS {
                    break;
                }
            }
            assert_eq!(rank, E::BITS, "{label}: full binary rank on bank row {u}");
            let mut acc_masks = vec![0u64; pad_len];
            assert!(reduce_vec(row_target, &mut acc_masks, &basis).is_none());
            for (kv, mask) in row_vecs.iter().zip(acc_masks) {
                if mask == 0 {
                    continue;
                }
                let scale = GF2_64(mask);
                for (dst, &w) in u_ker.iter_mut().zip(kv) {
                    if w != 0 {
                        *dst ^= (GF2_64(w) * scale).0;
                    }
                }
            }
        }
        // Verify `bankRow_shift_off_data`: `u_ker` is strictly zero on every data-piece row!
        for u in b_rows..data_rows {
            assert!(
                u_ker[u * row_len..(u + 1) * row_len].iter().all(|&w| w == 0),
                "{label}: u_ker must vanish on data-piece row {u}"
            );
        }
        // Verify `UniformBankRow.bankRow_all_rounds_zero`: ALL 2 * bit_vars claim-batch clear rounds vanish!
        let z_prime: Vec<u64> = z.iter().zip(&u_ker).map(|(&a, &b)| a ^ b).collect();
        for u in 0..b_rows {
            let folded = dsig_binfield::poly::mle_eval_bits(
                &z_prime[u * row_len..(u + 1) * row_len], &r_batch[..6 + row_bits],
            );
            assert_eq!(folded, E::ZERO, "{label}: corrected bank row {u}");
        }
        let q_after = eval_q_batch(&z_prime);
        assert!(
            q_after.iter().all(|&x| x == E::ZERO),
            "{label}: BankRow 1-shot shift must clear all 2*bit_vars claim-batch rounds"
        );

        // Step 3: Assemble witness B's committed table and run the full shipped prover + verifier!
        for j in 0..batch_slots {
            bank_b[base_batch + j] = bank_a[base_batch + j] ^ delta_b_batch[j];
        }
        let mut table_b = vec![0u64; n_words];
        reserved.fill_committed_table(&data_b, &bank_b, &mut table_b).unwrap();
        for i in 0..n_words {
            if plan.is_uniform(i) {
                table_b[i] = table_a[i] ^ u_1[i] ^ u_ker[i];
            }
        }
        let (comm_b, pcs_state_b) = commit_coset(&plan, &table_b);
        assert_ne!(bound_a.root(), &comm_b.root, "{label}: stage-0 Merkle roots differ");
        let bound_b = BoundStatement::bind_with(
            &plan.params,
            &comm_b,
            &mut BinTranscript::new(b"shipped-bank-row-b"),
            LABEL_STATEMENT,
            LABEL_ROOTS,
            |_| {},
            |_| {},
        );

        let mut t_b = t_post_root.clone();
        let (hp0_b, hp1_b, claims_b, mut queries_b, sent_b) = run_co_prover(&data_b, &bank_b, &mut t_b);
        assert_eq!(sent_a, sent_b, "{label}: padded sends identical");
        assert_eq!(hp0_a, hp0_b, "{label}: WordAndCo HiddenProof identical");
        assert_eq!(hp1_a, hp1_b, "{label}: Wiring HiddenProof identical");
        assert_eq!(claims_a, claims_b, "{label}: hidden claims identical");

        let (batch_b, r_batch_b, batch_q_b) =
            prove_claim_batch_hidden(&reserved, &table_b, &claims_b, base_batch, &bank_b[base_batch..], &mut t_b).unwrap();
        assert_eq!(batch_a.to_bytes(), batch_b.to_bytes(), "{label}: ClaimBatchProof wire bytes identical");
        assert_eq!(r_batch, r_batch_b);
        if let Some(q) = batch_q_b {
            queries_b.push(q);
        }
        let word_claim_b = fold_bank_queries(&reserved, total_slots, &queries_b, &mut t_b).unwrap();
        assert_eq!(word_claim_a, word_claim_b, "{label}: folded WordClaim identical");

        let eval_b = (r_batch_b, batch_b.value);
        let mut t_b_red = t_b.clone();
        let pcs_b = plan
            .open_hidden_batch_encoded(&bound_b, &pcs_state_b, &eval_b, word_claim_b.as_ref(), FiberWire::Full, &mut t_b)
            .expect("witness B opens via shipped open_hidden_batch_encoded (Full)");
        let pcs_b_red = (!canopy).then(|| plan
            .open_hidden_batch_encoded(&bound_b, &pcs_state_b, &eval_b, word_claim_b.as_ref(), FiberWire::Reduced, &mut t_b_red)
            .expect("witness B opens via shipped open_hidden_batch_encoded (Reduced)"));

        // The public hash assumption concerns stage 0 alone. Keep all later trees and
        // all opened fibers, including repeated paths, in the byte comparison.
        let compare = |a: &pcs::BinPcsProof<E>, b: &pcs::BinPcsProof<E>| {
            let (mut a, mut b) = (a.clone(), b.clone());
            assert_ne!(a.openings[0].siblings, b.openings[0].siblings, "{label}: stage-0 Merkle siblings differ");
            a.openings[0].siblings.clear();
            b.openings[0].siblings.clear();
            if canopy {
                assert_ne!(a.canopies[0], b.canopies[0], "{label}: stage-0 canopies differ");
                a.canopies[0].clear();
                b.canopies[0].clear();
            }
            assert!(a == b, "{label}: all fields except stage-0 authentication must agree");
            assert_eq!(a.to_bytes(), b.to_bytes(), "{label}: algebraic opening bytes");
        };
        compare(&pcs_a, &pcs_b);
        if let Some(a) = &pcs_a_red {
            compare(a, pcs_b_red.as_ref().unwrap());
        }

        // Replay the paired witness from the same post-root transcript as A.
        let mut tv_b = t_post_root;
        tv_b.absorb_word(LABEL_RUN, 0);
        let mut rec0 = Recorder::verifier(base_co, shape_co, hp0_b.products());
        let h0 = co.verify_in(&layout, hp0_b.inner(), &mut rec0, &mut tv_b).unwrap();
        let mut vq = rec0.seal_verifier(hp0_b.cross(), hp0_b.opened(), &mut tv_b).unwrap();
        tv_b.absorb_word(LABEL_RUN, 1);
        let mut rec1 = Recorder::verifier(base_wr, shape_wr, hp1_b.products());
        let h1 = wiring.verify_in(&layout, hp1_b.inner(), &mut rec1, &mut tv_b).unwrap();
        vq.extend(rec1.seal_verifier(hp1_b.cross(), hp1_b.opened(), &mut tv_b).unwrap());
        let mut vclaims = h0;
        vclaims.extend(h1);
        let (vred, vbq) = verify_claim_batch_hidden(&reserved, &vclaims, base_batch, &batch_b, &mut tv_b).unwrap();
        if let Some(q) = vbq {
            vq.push(q);
        }
        let vwc = fold_bank_queries(&reserved, total_slots, &vq, &mut tv_b).unwrap();
        let mut tv_b_red = tv_b.clone();
        plan.verify_bound_encoded(&bound_b, &comm_b, core::slice::from_ref(&vred), vwc.as_ref(), &pcs_b, FiberWire::Full, &mut tv_b)
            .expect("witness B verifies under shipped verify_bound_encoded (Full)");
        if let Some(reduced) = &pcs_b_red {
            plan.verify_bound_encoded(&bound_b, &comm_b, core::slice::from_ref(&vred), vwc.as_ref(), reduced, FiberWire::Reduced, &mut tv_b_red)
                .expect("witness B verifies under shipped verify_bound_encoded (Reduced)");
        }
    }
}

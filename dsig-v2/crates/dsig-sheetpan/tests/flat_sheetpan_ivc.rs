//! End-to-end integration tests for the flat block-wide linear IVC over a conservation-receipt
//! chain (`bit_vars = 28`):
//! 1. Three-step self-recursive chain (`h = 0 -> h = 1 -> h = 2`, 192 receipts) under one
//!    constant `StepVk` (`step_vk_digest`) with `SSP1` serialization round-trips.
//! 2. `SheetpanOuterLabTipProof` (`SSA1`) compressed `Ring71` chain-tip wrap at `h = 2`.
//! 3. Verifier-level, recursive-prover-level, and direct witness-level adversarial soundness
//!    falsifiers covering the opening's sum-check rounds and fold terms, its high coefficient, the Keccak GKR's
//!    product, pack, position, value and input-reduction messages, stage-1 fibers, Merkle siblings/fibers/canopies,
//!    state chaining, `step_vk_digest`, genesis state, `nz_bit` (`H1`), `bshout_ind` (`H2`),
//!    `UnifiedStepCo` / `EvalVm` witness tampering, and receipt forgeries (a lowered last
//!    nullifier, an inflated balance, a receipt word swapped after the slot circuit saw it).

use std::time::Instant;

use dsig_binfield::{BinExt, GF2_64};
use dsig_sheetpan::circuit_layout::{CTRL_NZ_BIT, STEP_BSHOUT_DYN_END, SW_CTRL_LANE};
use dsig_sheetpan::receipt_step::{
    ABSORB_BUSHEL_ID, SLOT_GROSS, SLOT_NET, SLOT_NET_NEXT, SLOT_NULLIFIER, SLOT_NULLIFIER_CARRY,
    SLOT_NULLIFIER_GAP, SLOT_NULLIFIER_PREV, digest50_from_u64, fill_ascent400_aux,
};
use dsig_sheetpan::stmt::digest_to_words;
use dsig_sheetpan::structured::RowBinExtRegion;
use dsig_sheetpan::{
    BATCH_LANES, BushelReceipt, ReceiptChainParams, ReceiptChainTip, ReceiptStepError,
    SheetpanOuterLabTipProof, SheetpanStepProof, StepError, StepStmt, StepVk, execute_receipt_batch,
    prove_sheetpan_step, prove_sheetpan_outerlab_tip, prove_sheetpan_step_from_witness,
    synthesize_step_witness, verify_sheetpan_step, verify_sheetpan_outerlab_tip,
};

const PARAMS: ReceiptChainParams = ReceiptChainParams {
    asset_id: 0xA55E7,
    anchor_era: 77,
    nullifier_floor: [0u8; 50],
};

/// `BATCH_LANES` receipts with ascending 400-bit nullifiers `1000 * tag + 1 ..` (with high bytes
/// populated to exercise full 400-bit `Digest50` digests), alternating deposits and smaller
/// withdrawals, so the chain's balance grows by `64 * 5` per batch.
fn make_batch(tag: u64) -> [BushelReceipt; BATCH_LANES] {
    core::array::from_fn(|l| {
        let k = (l as u64) + 1 + tag * 1000;
        let mut vk_d = digest50_from_u64(k.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        vk_d[49] = (0xA0 + tag) as u8;
        let mut pre_c = digest50_from_u64(k.wrapping_mul(11) ^ (tag << 17));
        pre_c[49] = (0xB0 + tag) as u8;
        let mut post_c = digest50_from_u64(k.wrapping_mul(17).wrapping_add(0x1234_5678));
        post_c[49] = (0xC0 + tag) as u8;
        let mut nf = digest50_from_u64(k);
        nf[49] = (tag + 1) as u8;
        BushelReceipt {
            bushel_id: 2 + tag,
            vk_digest: vk_d,
            instance_id: k.wrapping_mul(5).wrapping_add(tag),
            prev_commit: pre_c,
            post_commit: post_c,
            nullifier: nf,
            asset_id: PARAMS.asset_id,
            amt_in: if l % 2 == 0 { 100 + k } else { 0 },
            amt_out: if l % 2 == 0 { 0 } else { 90 + k - 1 },
            era: PARAMS.anchor_era + (k % 5),
            step_proof_tag: k.wrapping_mul(0xD6E8_FEB8_6659_FD93),
        }
    })
}

fn tip_after(prev: &ReceiptChainTip, receipts: &[BushelReceipt; BATCH_LANES]) -> ReceiptChainTip {
    execute_receipt_batch(&PARAMS, &prev.state, receipts).expect("valid batch")[BATCH_LANES - 1].tip
}

#[test]
fn flat_sheetpan_ivc_three_step_chain_outerlab_tip_and_adversarial_falsifiers() {
    // --------------------------------------------------------------------------------------------
    // 0. Build the static `StepVk` (shared identically across every recursive height h = 0, 1, 2).
    // --------------------------------------------------------------------------------------------
    let t_vk = Instant::now();
    let vk = StepVk::build();
    let vk_ms = t_vk.elapsed().as_secs_f64() * 1000.0;
    let kp = &vk.keccak_plan;
    println!(
        "[IVC] StepVk built in {vk_ms:.1} ms | bit_vars={} Q={} pow_bits={} | Keccak={}/{} (t_calls={} n_prog={}) | bshout_q={}/{}",
        vk.layout.bit_vars(),
        dsig_sheetpan::circuit_layout::STEP_Q,
        dsig_sheetpan::circuit_layout::STEP_POW_BITS,
        kp.total_used,
        dsig_sheetpan::circuit_layout::STEP_KECCAK_INSTANCES,
        kp.t_calls,
        kp.n_prog,
        vk.q_end,
        1usize << dsig_sheetpan::circuit_layout::STEP_BSHOUT_LOG_N,
    );

    let g_tip = PARAMS.genesis_tip();
    let genesis = g_tip.state.root_bytes();
    let txs_0 = make_batch(0);
    let txs_1 = make_batch(1);
    let txs_2 = make_batch(2);

    let tip_c0 = tip_after(&g_tip, &txs_0);
    let tip_c1 = tip_after(&tip_c0, &txs_1);
    let tip_c2 = tip_after(&tip_c1, &txs_2);
    let (cur_0, cur_1, cur_2) = (tip_c0.state.root_bytes(), tip_c1.state.root_bytes(), tip_c2.state.root_bytes());
    // Each batch takes in 64 * 5 more than it pays out: that is the fee the chain has burned.
    assert_eq!((tip_c0.state.net, tip_c2.state.net), (320, 960));
    let mut exp_nf2 = digest50_from_u64(2064);
    exp_nf2[49] = 3;
    assert_eq!(tip_c2.state.last_nullifier, exp_nf2);
    assert_ne!(cur_0, genesis);
    assert_ne!(cur_1, cur_0);
    assert_ne!(cur_2, cur_1);

    // --------------------------------------------------------------------------------------------
    // 1. 3-Step Self-Recursive Chain: h = 0 -> h = 1 -> h = 2 (192 transitions total)
    // --------------------------------------------------------------------------------------------
    let t0 = Instant::now();
    let (pi_0, reached_0) = prove_sheetpan_step(&vk, &g_tip, &g_tip, &txs_0, None, [0x10; 32])
        .expect("prove h=0 genesis");
    assert_eq!(reached_0, tip_c0);
    let prove_0_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(
        pi_0.stmt,
        StepStmt {
            step_vk_digest: vk.step_vk_digest,
            genesis_state: genesis,
            current_state: cur_0,
            height: 0,
            total_txs: BATCH_LANES as u64,
        }
    );
    let tv0 = Instant::now();
    verify_sheetpan_step(&vk, &pi_0).expect("verify h=0 genesis");
    let verify_0_ms = tv0.elapsed().as_secs_f64() * 1000.0;

    let raw_0 = pi_0.to_bytes();
    assert_eq!(raw_0.len() % 8, 0, "SSP1 wire proof must be 8-byte aligned");
    let dec_0 = SheetpanStepProof::from_bytes(&raw_0).expect("decode SSP1 h=0");
    assert_eq!(dec_0, pi_0);
    assert!(SheetpanStepProof::from_bytes(&raw_0[..raw_0.len() - 1]).is_none());
    assert!(SheetpanStepProof::from_bytes(&[raw_0.as_slice(), &[0u8]].concat()).is_none());
    // Non-zero StepStmt padding byte inside SSP1 wire header must be rejected.
    {
        let mut bad_pad = raw_0.clone();
        bad_pad[8 + dsig_sheetpan::STEP_STMT_BYTES] ^= 1;
        assert!(SheetpanStepProof::from_bytes(&bad_pad).is_none());
    }
    // Malformed canopies (empty, truncated, or mutated digests) must be rejected by both
    // `SheetpanStepProof::from_bytes` and `verify_sheetpan_step` (C-07).
    {
        let mut empty_can = pi_0.clone();
        empty_can.canopies[0].clear();
        assert!(SheetpanStepProof::from_bytes(&empty_can.to_bytes()).is_none());
        assert!(verify_sheetpan_step(&vk, &empty_can).is_err());

        let mut short_can = pi_0.clone();
        short_can.canopies[1].pop();
        assert!(SheetpanStepProof::from_bytes(&short_can.to_bytes()).is_none());
        assert!(verify_sheetpan_step(&vk, &short_can).is_err());

        let mut bad_c0 = pi_0.clone();
        bad_c0.canopies[0][0][0] ^= 1;
        assert!(verify_sheetpan_step(&vk, &bad_c0).is_err());

        let mut bad_c1 = pi_0.clone();
        bad_c1.canopies[1][0][0] ^= 1;
        assert!(verify_sheetpan_step(&vk, &bad_c1).is_err());
    }
    println!(
        "[IVC] h=0 (txs=64):  prove={prove_0_ms:.1} ms | verify={verify_0_ms:.1} ms | SSP1 verifier={} B (full w/ canopies={} B)",
        pi_0.verifier_proof_bytes(),
        raw_0.len(),
    );

    let t1 = Instant::now();
    let (pi_1, reached_1) = prove_sheetpan_step(&vk, &g_tip, &tip_c0, &txs_1, Some(&dec_0), [0x11; 32])
        .expect("prove h=1 recursive over h=0");
    assert_eq!(reached_1, tip_c1);
    let prove_1_ms = t1.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(
        pi_1.stmt,
        StepStmt {
            step_vk_digest: vk.step_vk_digest,
            genesis_state: genesis,
            current_state: cur_1,
            height: 1,
            total_txs: (2 * BATCH_LANES) as u64,
        }
    );
    let tv1 = Instant::now();
    verify_sheetpan_step(&vk, &pi_1).expect("verify h=1 recursive");
    let verify_1_ms = tv1.elapsed().as_secs_f64() * 1000.0;

    let raw_1 = pi_1.to_bytes();
    let dec_1 = SheetpanStepProof::from_bytes(&raw_1).expect("decode SSP1 h=1");
    assert_eq!(dec_1, pi_1);
    println!(
        "[IVC] h=1 (txs=128): prove={prove_1_ms:.1} ms | verify={verify_1_ms:.1} ms | SSP1 verifier={} B (full w/ canopies={} B)",
        pi_1.verifier_proof_bytes(),
        raw_1.len(),
    );

    let t2 = Instant::now();
    let (pi_2, reached_2) = prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&dec_1), [0x12; 32])
        .expect("prove h=2 recursive over h=1");
    assert_eq!(reached_2, tip_c2);
    let prove_2_ms = t2.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(
        pi_2.stmt,
        StepStmt {
            step_vk_digest: vk.step_vk_digest,
            genesis_state: genesis,
            current_state: cur_2,
            height: 2,
            total_txs: (3 * BATCH_LANES) as u64,
        }
    );
    assert_eq!(pi_0.stmt.step_vk_digest, vk.step_vk_digest);
    assert_eq!(pi_1.stmt.step_vk_digest, vk.step_vk_digest);
    assert_eq!(pi_2.stmt.step_vk_digest, vk.step_vk_digest);
    let tv2 = Instant::now();
    verify_sheetpan_step(&vk, &pi_2).expect("verify h=2 recursive");
    let verify_2_ms = tv2.elapsed().as_secs_f64() * 1000.0;

    let raw_2 = pi_2.to_bytes();
    let dec_2 = SheetpanStepProof::from_bytes(&raw_2).expect("decode SSP1 h=2");
    assert_eq!(dec_2, pi_2);
    println!(
        "[IVC] h=2 (txs=192): prove={prove_2_ms:.1} ms | verify={verify_2_ms:.1} ms | SSP1 verifier={} B (full w/ canopies={} B)",
        pi_2.verifier_proof_bytes(),
        raw_2.len(),
    );
    println!(
        "[IVC] SSP1 h=2 breakdown: opening={} B, batch={} B, keccak={} B, canopy={} B, unified={} B",
        pi_2.opening.to_bytes().len(),
        pi_2.batch.to_bytes().len(),
        pi_2.keccak.to_bytes().len(),
        pi_2.canopy.to_bytes().len(),
        pi_2.unified.to_bytes().len(),
    );

    // --------------------------------------------------------------------------------------------
    // 2. SlabOuterLabProof (`SSA1`) Chain-Tip Compression at h = 2
    // --------------------------------------------------------------------------------------------
    let ta_p = Instant::now();
    let (tip_2, _) = prove_sheetpan_outerlab_tip(&vk, &g_tip, &tip_c1, &txs_2, Some(&dec_1), [0x22; 32])
        .expect("prove h=2 OuterLab71 tip");
    let outerlab_prove_ms = ta_p.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(tip_2.stmt, pi_2.stmt);

    let ta_v = Instant::now();
    verify_sheetpan_outerlab_tip(&vk, &tip_2).expect("verify h=2 OuterLab71 tip");
    let outerlab_verify_ms = ta_v.elapsed().as_secs_f64() * 1000.0;

    let raw_tip = tip_2.to_bytes(&vk).expect("encode SSA1");
    let dec_tip = SheetpanOuterLabTipProof::from_bytes(&vk, &raw_tip).expect("decode SSA1");
    assert_eq!(dec_tip, tip_2);
    assert!(SheetpanOuterLabTipProof::from_bytes(&vk, &raw_tip[..raw_tip.len() - 1]).is_none());
    assert!(
        SheetpanOuterLabTipProof::from_bytes(&vk, &[raw_tip.as_slice(), &[0u8]].concat()).is_none()
    );
    {
        let mut bad_pad = raw_tip.clone();
        bad_pad[8 + dsig_sheetpan::STEP_STMT_BYTES] ^= 1;
        assert!(SheetpanOuterLabTipProof::from_bytes(&vk, &bad_pad).is_none());
    }
    verify_sheetpan_outerlab_tip(&vk, &dec_tip).expect("verify decoded SSA1");

    let outerlab_params = dsig_sheetpan::step::sheetpan_outerlab_params(&vk).unwrap();
    assert_eq!(
        outerlab_params.tier(),
        dsig_compress::SecurityTier::Standard128,
        "SSA1 must enforce SecurityTier::Standard128 (H-05)"
    );
    let outerlab_only_bytes = tip_2.outerlab.to_bytes(&outerlab_params).len();
    println!(
        "[IVC] h=2 SSA1 OuterLab71 tip: prove={outerlab_prove_ms:.1} ms | verify={outerlab_verify_ms:.1} ms | SSA1 total={} B (outerlab={} B, batch={} B, keccak={} B, canopy={} B, unified={} B) | ratio vs SSP1 verifier={:.2}x",
        raw_tip.len(),
        outerlab_only_bytes,
        tip_2.batch.to_bytes().len(),
        tip_2.keccak.to_bytes().len(),
        tip_2.canopy.to_bytes().len(),
        tip_2.unified.to_bytes().len(),
        (pi_2.verifier_proof_bytes() as f64) / (raw_tip.len() as f64),
    );

    // Tampered SSA1 tip must be rejected.
    {
        let mut bad_tip = tip_2.clone();
        bad_tip.unified.table_val ^= BinExt::ONE;
        assert!(verify_sheetpan_outerlab_tip(&vk, &bad_tip).is_err());

        let mut bad_tip_stmt = tip_2.clone();
        bad_tip_stmt.stmt.current_state[0] ^= 1;
        assert!(verify_sheetpan_outerlab_tip(&vk, &bad_tip_stmt).is_err());
    }

    // --------------------------------------------------------------------------------------------
    // 3. Adversarial Soundness Falsifiers (Verifier + In-Circuit Recursive Prover + Direct Witness)
    // --------------------------------------------------------------------------------------------
    // 3a. A tampered round of the opening's sum-check, in its folding part and in its last rounds,
    //     rejected both externally and in-circuit.
    for (k, seed) in [(0usize, 0x31u8), (15, 0x32)] {
        let mut bad = pi_1.clone();
        bad.opening.pcs.sumcheck[k][0] ^= BinExt::ONE;
        assert!(verify_sheetpan_step(&vk, &bad).is_err(), "tampered sum-check round {k} must fail verify");
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad), [seed; 32]).is_err(),
            "tampered sum-check round {k} must fail in-circuit witness check"
        );
    }

    // 3a'. A tampered `beta` term `(e0, e1)` of a fold round, and the final polynomial's high
    //      coefficient, rejected both externally and in-circuit.
    for (k, i, seed) in [(0usize, 0usize, 0x3Au8), (9, 1, 0x3B)] {
        let mut bad = pi_1.clone();
        bad.opening.pcs.fold_terms[k][i] ^= BinExt::ONE;
        assert!(verify_sheetpan_step(&vk, &bad).is_err(), "tampered fold term {k}.{i} must fail verify");
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad), [seed; 32]).is_err(),
            "tampered fold term {k}.{i} must fail in-circuit witness check"
        );
    }
    {
        let mut bad = pi_1.clone();
        *bad.opening.pcs.final_coeffs.last_mut().unwrap() ^= BinExt::ONE;
        assert!(verify_sheetpan_step(&vk, &bad).is_err(), "tampered high coefficient must fail verify");
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad), [0x3C; 32]).is_err(),
            "tampered high coefficient must fail in-circuit witness check"
        );
    }

    // 3a''. Tampered Keccak GKR messages (a product coefficient, a pack round, a position round, a
    //       value, an input-reduction round), rejected both externally and in-circuit.
    {
        let lp0 = &pi_1.keccak.layers()[0];
        let per_layer = lp0.product.len() + lp0.packs.len() + lp0.positions.len() + lp0.values.len();
        let top = pi_1.keccak.top().len();
        let elem = |l: usize, off: usize| top + l * per_layer + off;
        let (packs, positions, values) = (lp0.product.len(), lp0.product.len() + lp0.packs.len(), per_layer - 3);
        let bottom = top + pi_1.keccak.layers().len() * per_layer;
        for (what, e, seed) in [
            ("product coefficient", elem(4, 9), 0x3Du8),
            ("pack round", elem(7, packs + 3), 0x3E),
            ("position round", elem(2, positions + 5), 0x3F),
            ("value", elem(11, values + 2), 0x40),
            ("input round", bottom + 7, 0x41),
        ] {
            let mut bytes = pi_1.keccak.to_bytes();
            bytes[16 + 40 * e] ^= 1;
            let mut bad = pi_1.clone();
            bad.keccak = dsig_keccak_gkr::GkrProof::from_bytes(&bytes).unwrap();
            assert!(verify_sheetpan_step(&vk, &bad).is_err(), "tampered Keccak GKR {what} must fail verify");
            assert!(
                prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad), [seed; 32]).is_err(),
                "tampered Keccak GKR {what} must fail in-circuit witness check"
            );
        }
    }

    // 3b. A tampered sent symbol of a stage-1 fiber (the folded ones are not sent) rejected both
    //     externally and in-circuit.
    {
        let mut bad = pi_1.clone();
        bad.opening.pcs.openings[1].ext_fibers[0] ^= BinExt::ONE;
        assert!(verify_sheetpan_step(&vk, &bad).is_err(), "tampered Stage 1 fiber must fail verify");
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad), [0x30; 32]).is_err(),
            "tampered Stage 1 fiber must fail in-circuit"
        );
    }

    // 3c. Tampered Merkle sibling, fiber, and canopy leaf rejected both externally and in-circuit.
    {
        let mut bad_sib = pi_1.clone();
        bad_sib.opening.pcs.openings[0].siblings[0][0] ^= 1;
        assert!(verify_sheetpan_step(&vk, &bad_sib).is_err(), "tampered Merkle sibling must fail verify");
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad_sib), [0x33; 32]).is_err(),
            "tampered Merkle sibling must fail in-circuit"
        );

        let mut bad_fib = pi_1.clone();
        bad_fib.opening.pcs.openings[0].base_fibers[0] =
            GF2_64(bad_fib.opening.pcs.openings[0].base_fibers[0].0 ^ 1);
        assert!(verify_sheetpan_step(&vk, &bad_fib).is_err(), "tampered Stage 0 fiber must fail verify");
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad_fib), [0x34; 32]).is_err(),
            "tampered Stage 0 fiber must fail in-circuit"
        );

        let mut bad_canopy = pi_1.clone();
        bad_canopy.canopies[0][0][0] ^= 1;
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad_canopy), [0x35; 32]).is_err(),
            "tampered canopy leaf must fail in-circuit Canopy01 root check"
        );
    }

    // 3d. Broken `prev_state` chain rejected.
    {
        // A tip whose opening is not the preimage of its root, and a real tip that is not the
        // parent's.
        let mut wrong_prev = tip_c1;
        wrong_prev.state.root[0] ^= 1;
        assert_eq!(
            prove_sheetpan_step(&vk, &g_tip, &wrong_prev, &txs_2, Some(&pi_1), [0x36; 32]).err(),
            Some(StepError::Receipt(ReceiptStepError::BadOpening)),
        );
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c0, &txs_2, Some(&pi_1), [0x36; 32]).is_err(),
            "broken prev_state chain must be rejected"
        );
        // Receipts that do not extend the chain: a replayed batch, another asset, an overdraft.
        assert_eq!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_1, Some(&pi_1), [0x36; 32]).err(),
            Some(StepError::Receipt(ReceiptStepError::NullifierNotAscending(0))),
        );
        let mut other_asset = txs_2;
        other_asset[9].asset_id ^= 1;
        assert_eq!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &other_asset, Some(&pi_1), [0x36; 32]).err(),
            Some(StepError::Receipt(ReceiptStepError::AssetMismatch(9))),
        );
        let mut overdraft = txs_2;
        overdraft[1].amt_out = u64::MAX;
        assert_eq!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &overdraft, Some(&pi_1), [0x36; 32]).err(),
            Some(StepError::Receipt(ReceiptStepError::Overdrawn(1))),
        );
        let mut bad_cur = pi_1.clone();
        bad_cur.stmt.current_state[0] ^= 1;
        assert!(verify_sheetpan_step(&vk, &bad_cur).is_err(), "mutated current_state must fail verify");
    }

    // 3e. Mismatched `step_vk_digest` rejected.
    {
        let mut bad_vk = pi_1.clone();
        bad_vk.stmt.step_vk_digest[0] ^= 1;
        assert!(verify_sheetpan_step(&vk, &bad_vk).is_err(), "mismatched step_vk_digest must fail verify");
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &tip_c1, &txs_2, Some(&bad_vk), [0x37; 32]).is_err(),
            "mismatched parent step_vk_digest must be rejected"
        );
    }

    // 3f. Forged `genesis_state` at `h = 0` rejected.
    {
        // A well-formed genesis of another chain (same asset, an earlier anchor era).
        let fake_prev = ReceiptChainParams { anchor_era: PARAMS.anchor_era - 1, ..PARAMS }.genesis_tip();
        assert!(
            prove_sheetpan_step(&vk, &g_tip, &fake_prev, &txs_0, None, [0x38; 32]).is_err(),
            "forged genesis prev_state must be rejected"
        );
        let mut bad_g = pi_0.clone();
        bad_g.stmt.genesis_state[0] ^= 1;
        assert!(verify_sheetpan_step(&vk, &bad_g).is_err(), "mutated genesis_state must fail verify");
    }

    // 3g. Direct malicious-prover witness-level tamper tests via `prove_sheetpan_step_from_witness`:
    //     bypass local `check_witness` and prove over a corrupted table to confirm the cryptographic
    //     verifier (`nz_bit` H1, `bshout_ind` H2, `UnifiedStepCo` / `EvalVm`) rejects every forgery!
    let parent_0 = pi_0.to_parent_input();
    let honest_words_1 =
        synthesize_step_witness(&vk, &pi_1.stmt, &g_tip, &tip_c0, &txs_1, Some(&parent_0))
            .expect("honest h=1 witness");

    // 3g(i). H1 `nz_bit` forgery: force `nz_bit = 0` in both `words` and `alg_main` at `h = 1`.
    {
        let mut w_bad_nz = honest_words_1.clone();
        let sw_base = vk.layout.word_range(vk.segs.words).start;
        w_bad_nz[sw_base + SW_CTRL_LANE * 32 + CTRL_NZ_BIT] = 0;
        let am = &mut w_bad_nz[vk.layout.word_range(vk.segs.alg_main)];
        RowBinExtRegion::write_slot(am, 3, vk.slots.nz_bit_lane, vk.slots.nz_bit_slot, BinExt::ZERO);

        let forged = prove_sheetpan_step_from_witness(&vk, &pi_1.stmt, w_bad_nz, [0x41; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "H1 falsifier: verifier MUST reject forged nz_bit=0 at h=1"
        );
    }

    // 3g(ii). H2 `bshout_ind` forgery: corrupt a static `EvalVm` query address in `bshout_ind`.
    {
        let mut w_bad_bs = honest_words_1.clone();
        let bi_base = vk.layout.word_range(vk.segs.bshout_ind).start;
        w_bad_bs[bi_base + STEP_BSHOUT_DYN_END] ^= 1u64 << 32;

        let forged = prove_sheetpan_step_from_witness(&vk, &pi_1.stmt, w_bad_bs, [0x42; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "H2 falsifier: verifier MUST reject mutated bshout_ind address"
        );
    }

    // 3g(iii). Forged inner transcript / `EvalVm` input: flip `uni_table_val` in `alg_main`.
    {
        let mut w_bad_tr = honest_words_1.clone();
        let am = &mut w_bad_tr[vk.layout.word_range(vk.segs.alg_main)];
        let s = vk.slots.uni_table_val as usize;
        let cur_val = RowBinExtRegion::read_slot(am, 3, s >> 3, s & 7);
        RowBinExtRegion::write_slot(am, 3, s >> 3, s & 7, cur_val ^ BinExt::ONE);

        let forged = prove_sheetpan_step_from_witness(&vk, &pi_1.stmt, w_bad_tr, [0x43; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "UnifiedStepCo/EvalVm falsifier: verifier MUST reject forged alg_main transcript slot"
        );
    }

    // 3h. Receipt forgeries at `h = 1` (which starts from `tip_c0`: last nullifier 64, balance 320).
    //     Each keeps every row of the slot circuit satisfied, so only the links to the Keccak
    //     coprocessor and to the re-hashed previous block can catch it.
    let batch_base = vk.layout.word_range(vk.segs.batch).start;
    let keccak_base = vk.layout.word_range(vk.segs.keccak).start;
    assert_eq!(
        &honest_words_1[batch_base + SLOT_NULLIFIER_PREV..batch_base + SLOT_NULLIFIER_PREV + 7],
        &digest_to_words(&tip_c0.state.last_nullifier)
    );
    assert_eq!(honest_words_1[batch_base + SLOT_NET], tip_c0.state.net);

    // 3h(i). Receipt 0 pretends the chain's last nullifier was 0, which would let an already
    //        absorbed nullifier be absorbed again.
    {
        let mut w_low = honest_words_1.clone();
        let zero_nf = [0u64; 7];
        let next_nf: [u64; 7] = w_low[batch_base + SLOT_NULLIFIER..batch_base + SLOT_NULLIFIER + 7]
            .try_into()
            .unwrap();
        let (gap, carries) = fill_ascent400_aux(&zero_nf, &next_nf);
        w_low[batch_base + SLOT_NULLIFIER_PREV..batch_base + SLOT_NULLIFIER_PREV + 7]
            .copy_from_slice(&zero_nf);
        w_low[batch_base + SLOT_NULLIFIER_GAP..batch_base + SLOT_NULLIFIER_GAP + 7]
            .copy_from_slice(&gap);
        w_low[batch_base + SLOT_NULLIFIER_CARRY..batch_base + SLOT_NULLIFIER_CARRY + 6]
            .copy_from_slice(&carries);
        let forged = prove_sheetpan_step_from_witness(&vk, &pi_1.stmt, w_low, [0x45; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "receipt falsifier: verifier MUST reject a last nullifier that is not the previous block's"
        );
    }

    // 3h(ii). Receipt 0 starts from a balance a million above the chain's and carries it on.
    {
        let mut w_rich = honest_words_1.clone();
        for word in [SLOT_NET, SLOT_GROSS, SLOT_NET_NEXT] {
            w_rich[batch_base + word] += 1_000_000;
        }
        let forged = prove_sheetpan_step_from_witness(&vk, &pi_1.stmt, w_rich, [0x46; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "receipt falsifier: verifier MUST reject a balance that is not the previous block's"
        );
    }

    // 3h(iii). The absorb of receipt 3 hashes another `bushel_id` than the one whose digest the
    //          chain continues from.
    {
        let mut w_swap = honest_words_1.clone();
        w_swap[keccak_base + (vk.keccak_plan.k_rcpt_b0 + 3) * 32 + ABSORB_BUSHEL_ID] ^= 1;
        let forged = prove_sheetpan_step_from_witness(&vk, &pi_1.stmt, w_swap, [0x47; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "receipt falsifier: verifier MUST reject an absorbed word the digest was not computed from"
        );
    }

    // 3g(iv). Forged Merkle canopy lookup in `canopy_q` (bypasses the witness check, caught by the
    //         canopy lookup's pointer link).
    {
        let mut w_bad_cq = honest_words_1;
        let cq_base = vk.layout.word_range(vk.segs.canopy_q).start;
        // Flip bit 0 of the Stage 0 canopy lookup value (port `5`, word `10` of query lane 0).
        w_bad_cq[cq_base + 10] ^= 1;

        let forged = prove_sheetpan_step_from_witness(&vk, &pi_1.stmt, w_bad_cq, [0x44; 32])
            .expect("malicious prover produces syntactically formed proof");
        assert!(
            verify_sheetpan_step(&vk, &forged).is_err(),
            "canopy lookup falsifier: verifier MUST reject forged canopy_q Merkle lookup value"
        );
    }

    println!("[IVC] ALL 3-step self-recursive IVC, SSA1 OuterLab71 tip, and adversarial falsifier checks PASSED!");
}

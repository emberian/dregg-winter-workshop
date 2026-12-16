//! One SDW1 view, from the unified header through the last prefix challenge.
//! The caller links pin low words to the graph, the inner point to the
//! shared reduction, and the recorded tape to its Keccak and squeeze checks.
//! The view VM enforces each chain's initial and final claim.

use crate::circuit::StepVk;
use crate::circuit_layout::{
    ParentSlots, STEP_BIT_VARS, STEP_BSHOUT_D, STEP_BSHOUT_LOG_N, STEP_OUTER_VARS, SumcheckMap,
    UnifiedPrefixChallenges, record_unified_prefix,
};
use crate::circuit_vm::pin_slot;
use crate::gadgets::{
    SumcheckHighDegLayout, emit_sumcheck_deg2_rows, emit_sumcheck_deg3_rows,
    emit_sumcheck_deg4_monomial_rows, fill_sumcheck_deg2, fill_sumcheck_deg3,
    fill_sumcheck_deg4_monomial,
};
use crate::structured::{
    LinkRangeRule, RowBinExtLin as Lin, RowBinExtRegion as Region, RowBinExtTerm as Term,
};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::{UnifiedStepProof, UnifiedStepSpec};
use crate::vm::SlotId;
use dsig_binfield::{BinExt as E, GF2_64};
use dsig_slab::{Layout, SegId};

pub const VARS: usize = 25;

// No SSP1 base-fold gadget in a prefix. Its low lanes can hold the
// complete high-degree product, saving a second segment per view.
const PRODUCT: SumcheckHighDegLayout = SumcheckHighDegLayout {
    base_lane: 0,
    count: STEP_BSHOUT_LOG_N,
    deg: STEP_BSHOUT_D + 1,
};

fn arena<'a>(layout: &Layout, main: SegId, words: &'a mut [u64]) -> Result<&'a mut [u64], String> {
    if words.len() != layout.words() || layout.segments().get(main.0).is_none_or(|s| s.vars != VARS)
    {
        return Err("SDW1 view arena geometry".into());
    }
    Ok(&mut words[layout.word_range(main)])
}

fn put(am: &mut [u64], slot: SlotId, value: E) {
    Region::write_slot(am, 0, slot as usize, 0, value);
}

fn link(spec: &mut UnifiedStepSpec, seg: SegId, src: (usize, usize), dst: SlotId, count: usize) {
    spec.link_ranges.push(LinkRangeRule {
        src_seg: seg,
        src_word_base: 8 * (8 * src.0 + src.1),
        src_stride_log: 6,
        dst_seg: seg,
        dst_word_base: 8 * dst as usize,
        dst_stride_log: 3,
        count,
        word_pairs: (0..5).map(|k| (k, k)).collect(),
    });
}

/// Record one child of the binary reduction. Its own inner message and
/// table value are deliberately left to the joint inner recorder.
#[allow(clippy::too_many_arguments)]
pub fn record(
    layout: &Layout,
    main: SegId,
    vk: &StepVk,
    child_spec: &UnifiedStepSpec,
    pins: &[u64],
    proof: &UnifiedStepProof,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let am = arena(layout, main, words)?;
    let slots = &vk.slots;
    let sc = &slots.sc;
    let dims = child_spec.link_dims();
    if pins.len() != child_spec.dynamic_positions.len()
        || pins.len() > 17 * 8
        || child_spec.max_outer_vars() != STEP_OUTER_VARS
        || dims
            != (
                slots.uni_tau_r.len(),
                slots.uni_tau_l.len(),
                slots.uni_tau_p.len(),
            )
        || PRODUCT.num_lanes() > sc.deg2_start
    {
        return Err("SDW1 view shape".into());
    }
    let mut region = Region::new(main, 13, 3);
    // Every SDW1 child is live. The VM's conditional assertions must
    // never be bypassed by supplying a genesis flag.
    Region::write_slot(am, 3, slots.nz_bit_lane, slots.nz_bit_slot, E::ONE);
    region.push_lin(
        slots.nz_bit_lane,
        1,
        Lin::same(slots.nz_bit_slot as u32).with_const(E::ONE),
    );

    rec.absorb_const_app_digest(&child_spec.spec_digest());
    rec.absorb_const_app_digest(&vk.step_vk_digest);
    for (i, &pin) in pins.iter().enumerate() {
        let slot = pin_slot(slots, i);
        put(am, slot, E::from_gf64(GF2_64(pin)));
        rec.absorb_witness_words(main, 8 * slot as usize, &[pin]);
    }
    // Each low word is also consumed as a GF(2^64) subfield element.
    for j in 0..pins.len().min(8) {
        region.push_lin(
            sc.batch_outer,
            (pins.len() - j).div_ceil(8),
            Lin::same(j as u32).with_term(Term::same_gf64(j as u32, 0)),
        );
    }
    rec.absorb_const_count(0); // no independent prior claims

    let draws = std::cell::RefCell::new((dst, Vec::new()));
    let trace = record_unified_prefix(
        rec,
        proof,
        slots,
        main,
        main,
        PRODUCT.base_lane,
        |rec, seg, slot| {
            let mut draws = draws.borrow_mut();
            draws.0.push(SqueezeDstSpan {
                sqz_word_offset: rec.squeezed_words(),
                sqz_word_stride: 0,
                seg,
                base_word: 8 * slot as usize,
                stride_words: 0,
                count: 1,
                elem_words: 5,
            });
            let value = rec.challenge_ext().0;
            draws.1.push((slot, value));
            value
        },
        |_, at, values| {
            for (i, &v) in values.iter().enumerate() {
                Region::write_slot(am, 0, at / 8 + i, 0, v);
            }
        },
    )?;
    for (slot, value) in draws.into_inner().1 {
        put(am, slot, value);
    }
    fill_chains(am, slots, proof, &trace, &mut region);
    link(spec, main, PRODUCT.claim_loc(0), slots.bs_e_val, 1);
    link(
        spec,
        main,
        PRODUCT.claim_loc(PRODUCT.count),
        slots.bs_prod_final_eval,
        1,
    );
    link(
        spec,
        main,
        PRODUCT.chal_loc(0),
        slots.bs_prod_r_i[0],
        PRODUCT.count,
    );

    // The first eight coordinates occupy a single row, followed by
    // coordinate eight in the first slot of the next row (when present).
    slots.eq_be_ri.fill(am, &trace.uni_r_outer[..9]);
    slots.eq_word_ri.fill(am, &trace.uni_r_outer[6..14]);
    for (tree, input) in [
        (&slots.eq_be_ri, (sc.uni_outer, 4)),
        (&slots.eq_word_ri, (sc.uni_outer + 6, 4)),
        (&slots.eq_kg_slot, (sc.uni_inner + 9, 3)),
    ] {
        tree.emit_rows(&mut region);
        link(
            spec,
            main,
            input,
            SumcheckMap::slot_of(tree.base_lane, 0),
            tree.vars,
        );
    }
    spec.binext_regions.push(region);
    Ok(())
}

/// Emit only the actual rounds. No bridge row or free-standing inner
/// sumcheck is needed between the chains of a view.
fn fill_chains(
    am: &mut [u64],
    slots: &ParentSlots,
    proof: &UnifiedStepProof,
    trace: &UnifiedPrefixChallenges,
    region: &mut Region,
) {
    let sc = &slots.sc;
    // Presence, counts and message widths were checked by the shared recorder.
    let bs = proof.bshout.as_ref().unwrap();
    let rf = proof.ring_frob.as_ref().unwrap();
    let fft = proof.fft_gkr.as_ref().unwrap();

    PRODUCT.emit_rows(region);
    let product = PRODUCT.fill(am, bs.e_val, &bs.prod_rounds, &trace.bs_r_i);
    put(am, slots.bs_prod_final_eval, product);
    for (&slot, &v) in slots.bs_prod_r_i.iter().zip(&trace.bs_r_i) {
        put(am, slot, v);
    }

    for (lane, init, rounds, r) in [
        (sc.bshout_k, bs.read, &bs.k_rounds, &trace.bs_r_k),
        (sc.rf_sc0, rf.w_eval, &rf.sc0_rounds, &trace.rf_r0),
    ] {
        emit_sumcheck_deg2_rows(region, lane, rounds.len());
        fill_sumcheck_deg2(am, lane, init, rounds, r);
    }
    for (lane, rounds, r) in [
        (sc.uni_outer, &proof.outer, &trace.uni_r_outer),
        (sc.bshout_oh, &bs.oh_rounds, &trace.bs_zp),
    ] {
        emit_sumcheck_deg3_rows(region, lane, rounds.len());
        fill_sumcheck_deg3(am, lane, E::ZERO, rounds, r);
    }
    let mut claim = rf.p_val;
    for (i, layer) in rf.layers.iter().enumerate() {
        if i > 0 {
            let gamma = Region::read_slot(am, 0, slots.rf_layer_gammas[i - 1] as usize, 0);
            claim = rf.layers[i - 1]
                .finals
                .iter()
                .rev()
                .fold(E::ZERO, |acc, &v| v ^ (gamma * acc));
        }
        let start = sc.rf_layers[i];
        emit_sumcheck_deg3_rows(region, start, layer.rounds.len());
        fill_sumcheck_deg3(am, start, claim, &layer.rounds, &trace.rf_layer_r[i]);
    }
    let mut value = fft.cw_val;
    for (i, layer) in fft.layers.iter().enumerate() {
        let start = sc.r4fft_layers[i];
        let scratch = slots.r4fft_t3_slot7_base + (start - sc.deg4_start);
        emit_sumcheck_deg4_monomial_rows(region, start, layer.rounds.len(), scratch);
        fill_sumcheck_deg4_monomial(
            am,
            start,
            scratch,
            value,
            &layer.rounds,
            &trace.r4fft_layer_rho_j[i],
        );
        let [a, b, c, d] = layer.finals;
        let [r, s] = trace.r4fft_betas[i];
        let lo = a ^ (r * (a ^ b));
        let hi = c ^ (r * (c ^ d));
        value = lo ^ (s * (lo ^ hi));
    }
}

/// Fill the VM's inner challenge slots. The caller links these 28 slots
/// to the first 28 challenges of the one shared 29-round inner chain.
pub fn bind_point(
    layout: &Layout,
    main: SegId,
    slots: &ParentSlots,
    rho: &[E],
    words: &mut [u64],
) -> Result<(), String> {
    let am = arena(layout, main, words)?;
    if rho.len() != STEP_BIT_VARS {
        return Err("SDW1 view point dimension".into());
    }
    for (i, &v) in rho.iter().enumerate() {
        Region::write_slot(am, 3, slots.sc.uni_inner + i, 3, v);
    }
    slots.eq_kg_slot.fill(am, &rho[9..18]);
    Ok(())
}

#[test]
fn two_view_chains_match_native_prefix_without_inner_rounds() {
    use crate::circuit_layout::build_genesis_dummy_parent;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::BinTranscript;
    use dsig_slab::Bits;

    let vk = StepVk::build();
    let mut proof = build_genesis_dummy_parent(vk.step_vk_digest).unified;
    proof.inner.clear();
    // A synthetic, valid prefix. Zero product and address claims coexist
    // with exactly the first one-hot indicator set. No final PCS claim.
    proof.bshout.as_mut().unwrap().oh_finals[0] = E::ONE;
    let layout = Layout::new(&[("left", VARS), ("right", VARS)]).unwrap();
    let mut words = vec![0; layout.words()];
    let mut spec = UnifiedStepSpec {
        word_regions: vec![],
        binext_regions: vec![],
        link_ranges: vec![],
        link_triples: vec![],
        dynamic_positions: vec![],
        min_link_dims: [0; 3],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        transcript: None,
        squeeze: None,
    };
    let context = b"sdw1/view/test";
    let mut native = BinTranscript::new(context);
    let mut rec = TranscriptRecorder::new(context);
    let mut dst = vec![];
    for (seg, n) in [(SegId(0), 63), (SegId(1), 34)] {
        let mut child = vk.spec.clone();
        child
            .dynamic_positions
            .extend(0..n - child.dynamic_positions.len());
        let pins: Vec<_> = (0..n).map(|i| (i + n) as u64).collect();
        let co = UnifiedStepCo {
            spec: &child,
            vk_digest: vk.step_vk_digest,
            dynamic_values: &pins,
            prior_claims: &[],
        };
        let _ = co.verify_prefix(&vk.layout, &proof, &mut native).unwrap();
        record(
            &layout, seg, &vk, &child, &pins, &proof, &mut rec, &mut dst, &mut words, &mut spec,
        )
        .unwrap();
    }
    let rho = native.challenge_exts(STEP_BIT_VARS);
    assert_eq!(
        rho,
        rec.challenge_exts(STEP_BIT_VARS)
            .into_iter()
            .map(|v| v.0)
            .collect::<Vec<_>>()
    );
    for seg in [SegId(0), SegId(1)] {
        bind_point(&layout, seg, &vk.slots, &rho, &mut words).unwrap();
    }
    spec.validate(&layout).unwrap();
    let check = |words: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words,
            },
            &[],
        )
    };
    check(&words).unwrap();
    let s = &vk.slots;
    for at in [
        s.nz_bit_lane * 64 + 8 * s.nz_bit_slot,
        8 * pin_slot(s, 4) as usize + 1,
        s.sc.uni_outer * 64 + 8,
        PRODUCT.base_lane * 64,
        s.sc.r4fft_layers[0] * 64 + 8,
        8 * s.bs_prod_r_i[0] as usize,
        layout.word_range(SegId(1)).start + s.eq_kg_slot.base_lane * 64,
    ] {
        words[at] ^= 1;
        assert!(check(&words).is_err(), "accepted modified word {at}");
        words[at] ^= 1;
    }
}

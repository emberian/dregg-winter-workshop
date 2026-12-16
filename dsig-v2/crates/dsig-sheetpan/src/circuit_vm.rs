//! Compiler translating every algebraic verification equation of the parent `SpineStep`
//! (`SimdWordAndCo`, `KeccakCo`, `SelfShoutCo`, `UnifiedStepCo` including `BinExtShout`,
//! `RingFrobGkr`, `Radix4FftGkr`, `TranscriptCheckSpec`, `SqueezeCheckSpec`, and `BinPcs::verify_bound`)
//! into a static multi-bank [`EvalVmProgram`].

use std::collections::{BTreeMap, HashMap};

use dsig_binfield::pcs::{Subspaces, dual_y_frob_tables};
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::keccak::DOMAIN_DUPLEX;
use dsig_slab::word_ops::{ShiftOp, WordSystem};
use dsig_slab::{Layout, SegId};

use crate::circuit_layout::{
    ParentSlots, STEP_BIT_VARS, STEP_BSHOUT_D, STEP_BSHOUT_DV, STEP_CANOPY_D, STEP_CANOPY_DV,
    STEP_CANOPY_LOG_K, STEP_CANOPY_LOG_N, STEP_CANOPY_VAL_BITS, STEP_D0, STEP_D_FINAL,
    KECCAK_IN_ROUNDS, KECCAK_PACK_ROUNDS, STEP_FINAL_VARS, STEP_KECCAK_LOG_INSTANCES, STEP_R4FFT_LAYERS, STEP_TOTAL_FOLDS,
    STEP_WORD_VARS, StepSegs, SumcheckMap,
};
use crate::keccak_gkr::KECCAK_GKR_LAYERS;
use crate::ring_frob_gkr::{RF_FROB_COUNT, RF_I_VARS, RF_LAYER_WIRES, RF_WORD_VARS};
use crate::stmt::STEP_STMT_WORDS;
use crate::structured::{LaneRef, RowBinExtRegion, StructWordRegion};
use crate::transcript_tape::{
    BLOCK_WORDS, PAD_TOP_WORD, RATE_WORDS, WitnessElemKind,
};
use crate::unified::UnifiedStepSpec;
use crate::vm::{EvalVmBuilder, EvalVmCapacityError, EvalVmGeometry, EvalVmProgram, SlotId};

const BIT_VARS: usize = 6;
const SLOT_BIT_VARS: usize = 9;

#[inline]
fn seg_selector_eq(vm: &mut EvalVmBuilder, layout: &Layout, seg: SegId, rho: &[SlotId]) -> SlotId {
    let s = layout.segment(seg);
    vm.eq_at_index(&rho[s.vars..], s.offset >> s.vars)
}

#[inline]
fn const_bit_sum_vm(
    vm: &mut EvalVmBuilder,
    c: u64,
    r_j: &[SlotId],
    eq_r_j: &[SlotId],
    cache: &mut HashMap<u64, SlotId>,
) -> SlotId {
    if c == 0 {
        return vm.zero();
    }
    if c == u64::MAX {
        return vm.one();
    }
    if let Some(&hit) = cache.get(&c) {
        return hit;
    }
    let res = match c {
        0x5555_5555_5555_5555 => vm.xor_one(r_j[0]),
        0x3333_3333_3333_3333 => vm.xor_one(r_j[1]),
        0x0F0F_0F0F_0F0F_0F0F => vm.xor_one(r_j[2]),
        0x00FF_00FF_00FF_00FF => vm.xor_one(r_j[3]),
        0x0000_FFFF_0000_FFFF => vm.xor_one(r_j[4]),
        0x0000_0000_FFFF_FFFF => vm.xor_one(r_j[5]),
        0x0000_0000_0000_FFFF => vm.eq_at_index(&r_j[4..6], 0),
        0x0000_0000_FFFF_0000 => vm.eq_at_index(&r_j[4..6], 1),
        0xFFFF_0000_0000_0000 => vm.eq_at_index(&r_j[4..6], 3),
        0x0000_FFFF_FFFF_FFFF => {
            let hi = vm.eq_at_index(&r_j[4..6], 3);
            vm.xor_one(hi)
        }
        _ if c.count_ones() > 32 => {
            let comp = const_bit_sum_vm(vm, !c, r_j, eq_r_j, cache);
            vm.xor_one(comp)
        }
        _ => {
            let mut items = Vec::new();
            let mut rem = c;
            while rem != 0 {
                let j = rem.trailing_zeros() as usize;
                items.push(eq_r_j[j]);
                rem &= rem - 1;
            }
            vm.sum_xor(&items)
        }
    };
    cache.insert(c, res);
    res
}

/// Pull a wide batch's wiring query through runs of word indices advancing
/// in lockstep with row indices. One run contributes
/// Σ_i eq(r_i, i) eq(ρ_w, i + δ), multiplied by the side and bit-shift
/// factors. The extra high bit of the word index is zero on the row side.
/// The source tape remains the ordinary validated flat WordSystem.
fn wide_batch_weight(
    vm: &mut EvalVmBuilder,
    sys: &WordSystem,
    rows: &[SlotId],
    cols: &[SlotId],
    r_j: &[SlotId],
    rho_j: &[SlotId],
    sides: [SlotId; 3],
) -> SlotId {
    let mut row_point = rows.to_vec();
    row_point.resize(cols.len(), vm.zero());
    let mut ranges = BTreeMap::<(u32, usize, isize), Vec<usize>>::new();
    for i in 0..sys.num_rows() {
        for side in 0..3 {
            for term in sys.row_terms(i, side) {
                let delta = term.word_index() as isize - i as isize;
                ranges.entry((term.op, side, delta)).or_default().push(i);
            }
        }
    }
    let mut factors = BTreeMap::<(u32, usize), Vec<SlotId>>::new();
    for ((op, side, delta), indices) in ranges {
        let mut rest = indices.as_slice();
        let accumulator = factors.entry((op, side)).or_default();
        while let Some(&start) = rest.first() {
            let mut count = 1;
            while rest.get(count) == Some(&(start + count)) {
                count += 1;
            }
            let column = start.checked_add_signed(delta).expect("validated word index");
            accumulator.push(vm.eq_shifted_range(&row_point, cols, start, column, count));
            rest = &rest[count..];
        }
    }
    let mut a = Vec::with_capacity(factors.len());
    let mut b = Vec::with_capacity(factors.len());
    for ((op, side), ranges) in factors {
        let shift = vm.shift_bilinear(ShiftOp::unpack(op).expect("validated shift"), r_j, rho_j);
        a.push(vm.mul(shift, sides[side]));
        b.push(vm.sum_xor(&ranges));
    }
    vm.dot(&a, &b)
}

/// Circular correlation of the two low five-bit equality tables. Entry d
/// sums all pairs whose source index minus destination index is d mod 32.
/// Insert bits from high to low. Equal bits double the old displacement,
/// unequal bits double it and add or subtract one.
fn rotations32(vm: &mut EvalVmBuilder, dst: &[SlotId], src: &[SlotId]) -> Vec<SlotId> {
    let mut weights = vec![vm.one()];
    for i in (0..5).rev() {
        let pos = vm.mul_one_xor(src[i], dst[i]);
        let neg = vm.mul_one_xor(dst[i], src[i]);
        let same = vm.sum_xor(&[vm.one(), dst[i], src[i]]);
        let n = weights.len();
        let mut next = Vec::with_capacity(2 * n);
        for k in 0..n {
            next.push(vm.mul(same, weights[k]));
            next.push(vm.dot(&[pos, neg], &[weights[k], weights[(k + 1) % n]]));
        }
        weights = next;
    }
    weights
}

fn irregular_shift(
    vm: &mut EvalVmBuilder,
    op: ShiftOp,
    r_j: &[SlotId],
    rho_j: &[SlotId],
    rotations: &mut Option<Vec<SlotId>>,
) -> SlotId {
    match op {
        ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
            let table = rotations.get_or_insert_with(|| rotations32(vm, r_j, rho_j));
            // A post-rotate shift moves the displacement
            // down one and drops the term at destination 0.
            let d = (rotr.wrapping_sub(sll1 as u8) & 31) as usize;
            let mut low = table[d];
            if sll1 {
                let dst0 = vm.eq_at_index(&r_j[..5], 0);
                let src_d = vm.eq_at_index(&rho_j[..5], d);
                low = vm.fma(dst0, src_d, low);
            }
            let dst = vm.eq_at_index(&r_j[5..], dst_hi as usize);
            let src = vm.eq_at_index(&rho_j[5..], src_hi as usize);
            vm.prod(&[dst, src, low])
        }
        ShiftOp::Rotr32(k) => {
            let table = rotations.get_or_insert_with(|| rotations32(vm, r_j, rho_j));
            let lane = vm.eq_eval(&r_j[5..], &rho_j[5..]);
            vm.mul(lane, table[(k & 31) as usize])
        }
        _ => vm.shift_bilinear(op, r_j, rho_j),
    }
}

fn group_by_coefficient(
    vm: &mut EvalVmBuilder,
    edges: BTreeMap<usize, Vec<SlotId>>,
) -> BTreeMap<SlotId, Vec<usize>> {
    let mut row = BTreeMap::<SlotId, Vec<usize>>::new();
    for (word, terms) in edges {
        let c = vm.sum_xor(&terms);
        if c != vm.zero() {
            row.entry(c).or_default().push(word);
        }
    }
    row
}

/// Group by the complete coefficient of each edge (i, w), including
/// all shifts and sides. For a coefficient c and word set W shared by
/// rows I, the contribution is c * (Σ_{i∈I} eq(r,i)) * (Σ_{w∈W} eq(ρ,w)).
/// Each edge appears once. XOR cancels duplicate terms.
fn irregular_batch_weight(
    vm: &mut EvalVmBuilder,
    sys: &WordSystem,
    rows: &[SlotId],
    cols: &[SlotId],
    r_j: &[SlotId],
    rho_j: &[SlotId],
    sides: [SlotId; 3],
) -> SlotId {
    let mut rotations = None;
    let mut weights = BTreeMap::new();
    let mut groups = BTreeMap::<(usize, SlotId), BTreeMap<Vec<usize>, Vec<SlotId>>>::new();
    let mut block = BTreeMap::<usize, Vec<SlotId>>::new();
    for i in 0..sys.num_rows() {
        let mut edges = BTreeMap::<usize, Vec<SlotId>>::new();
        for (side, &scale) in sides.iter().enumerate() {
            for term in sys.row_terms(i, side) {
                let weight = weights.entry((side, term.op)).or_insert_with(|| {
                    let shift = irregular_shift(vm, term.shift_op(), r_j, rho_j, &mut rotations);
                    vm.mul(scale, shift)
                });
                edges.entry(term.word_index()).or_default().push(*weight);
            }
        }
        // For sparse supports, evaluate the low bit of both indices
        // inside each 2x2 block. Adjacent rows often have identical
        // wiring up to this bit. Keep larger sets intact for prefix reuse.
        for (c, words) in group_by_coefficient(vm, edges) {
            // A singleton index domain has no low bit to split out.
            if words.len() > 4 || rows.is_empty() || cols.is_empty() {
                groups.entry((0, c)).or_default().entry(words).or_default().push(vm.eq_at_index(rows, i));
                continue;
            }
            let lo_i = vm.eq_at_index(&rows[..1], i & 1);
            for w in words {
                let lo_w = vm.eq_at_index(&cols[..1], w & 1);
                let term = vm.prod(&[lo_i, lo_w, c]);
                block.entry(w >> 1).or_default().push(term);
            }
        }
        if i & 1 != 0 || i + 1 == sys.num_rows() {
            for (c, words) in group_by_coefficient(vm, std::mem::take(&mut block)) {
                let hi = vm.eq_at_index(&rows[1..], i >> 1);
                groups.entry((1, c)).or_default().entry(words).or_default().push(hi);
            }
        }
    }

    let mut coefficients = Vec::new();
    let mut values = Vec::new();
    for ((skip, c), rectangles) in groups {
        let mut a = Vec::new();
        let mut b = Vec::new();
        // Lexicographic traversal visits a prefix before all extensions.
        // Reuse that sum for nested selectors (e.g. HOL memo).
        let mut prefixes = Vec::<(Vec<usize>, SlotId)>::new();
        for (words, row_terms) in rectangles {
            while prefixes.last().is_some_and(|(p, _)| !words.starts_with(p)) {
                prefixes.pop();
            }
            let (start, prev) = prefixes.last().map_or((0, vm.zero()), |(p, s)| (p.len(), *s));
            let mut terms = vec![prev];
            for &w in &words[start..] {
                terms.push(vm.eq_at_index(&cols[skip..], w));
            }
            let sum = vm.sum_xor(&terms);
            prefixes.push((words, sum));
            a.push(vm.sum_xor(&row_terms));
            b.push(sum);
        }
        coefficients.push(c);
        values.push(vm.dot(&a, &b));
    }
    vm.dot(&coefficients, &values)
}

/// Compile the complete parent verifier into one static [`EvalVmProgram`].
#[allow(clippy::too_many_arguments)]
pub fn compile_parent_verifier_vm(
    layout: &Layout,
    segs: &StepSegs,
    batch_sys: &WordSystem,
    slots: &ParentSlots,
    spec: &UnifiedStepSpec,
    geom: EvalVmGeometry,
) -> EvalVmProgram {
    try_compile_parent_verifier_vm(layout, segs, batch_sys, slots, spec, geom)
        .unwrap_or_else(|err| panic!("{err}"))
}

/// Compile a registered application against the fixed recursive geometry.
/// Inputs must already satisfy the layout, slot and range invariants of
/// [`compile_parent_verifier_vm`]. Reports exhaustion after spill and reuse.
pub fn try_compile_parent_verifier_vm(
    layout: &Layout,
    segs: &StepSegs,
    batch_sys: &WordSystem,
    slots: &ParentSlots,
    spec: &UnifiedStepSpec,
    geom: EvalVmGeometry,
) -> Result<EvalVmProgram, EvalVmCapacityError> {
    let compile = |irregular, geometry| {
        compile_with_wiring(layout, segs, batch_sys, slots, spec, geometry, Wiring::Parent { irregular })
            .map(|(program, _, _)| program)
    };
    // Keep the original lowering whenever it fits. Retry exhausted
    // arithmetic banks with a fresh builder and the same geometry.
    // Both failures report the original first exhausted resource.
    match compile(false, geom.clone()) {
        Err(e) if !matches!(e.resource, "constants" | "assertions") => compile(true, geom).map_err(|_| e),
        result => result,
    }
}

/// A view has no batch outer sumcheck. Its 17 lanes are available
/// for public GF(2^64) words embedded as extension elements.
pub(crate) fn pin_slot(slots: &ParentSlots, i: usize) -> SlotId {
    assert!(i < 17 * 8);
    SumcheckMap::slot_of(slots.sc.batch_outer + i / 8, i % 8)
}

/// Compile Binary::verify's reduction before its joint inner sumcheck.
/// The caller binds all five limbs at each pin_slot, fixes nz_bit to
/// one and supplies the low joint challenges at the usual uni_inner
/// challenge slots, including the linked EqTree inputs.
pub(crate) fn compile_view_prefix(
    vk: &crate::StepVk,
    spec: &UnifiedStepSpec,
    pins: &[u64],
) -> Result<(EvalVmProgram, SlotId, SlotId), crate::StepError> {
    let slots = &vk.slots;
    if pins.len() != spec.dynamic_positions.len()
        || pins.len() > 17 * 8
        || spec.link_dims() != (slots.uni_tau_r.len(), slots.uni_tau_l.len(), slots.uni_tau_p.len())
        || spec.max_outer_vars() != slots.uni_tau_outer.len()
        || spec.word_regions.len() != slots.uni_word_finals.len()
        || spec.binext_regions.len() != slots.uni_be_finals.len()
        || spec.bshout.is_none()
        || spec.ring_frob.is_none()
        || spec.fft_gkr.is_none()
        || spec.transcript.is_none()
        || spec.squeeze.is_none()
        || spec.validate(&vk.layout).is_err()
    {
        return Err(crate::StepError::BadStatement("incompatible SDW1 prefix layout"));
    }
    compile_with_wiring(
        &vk.layout, &vk.segs, &vk.batch_sys, slots, spec, vk.vm_program.geom.clone(), Wiring::View,
    )
    .map_err(crate::StepError::Capacity)
}

enum Wiring {
    Parent { irregular: bool },
    View,
}

fn compile_with_wiring(
    layout: &Layout,
    segs: &StepSegs,
    batch_sys: &WordSystem,
    slots: &ParentSlots,
    spec: &UnifiedStepSpec,
    geom: EvalVmGeometry,
    wiring: Wiring,
) -> Result<(EvalVmProgram, SlotId, SlotId), EvalVmCapacityError> {
    let parent = matches!(wiring, Wiring::Parent { .. });
    let mut vm = EvalVmBuilder::new(geom);

    let sc = &slots.sc;
    let uni_rho = SumcheckMap::deg2_chals(sc.uni_inner, STEP_BIT_VARS);
    let uni_r_outer = SumcheckMap::deg3_chals(sc.uni_outer, spec.max_outer_vars());

    // Zero-VM-op `EqTree` lookup slices (`eq(r_outer[0..9])`, `eq(uni_rho[9..18])`, `eq(r_outer[6..14])`).
    let eq_be_ri: Vec<SlotId> = (0..(1usize << slots.eq_be_ri.vars))
        .map(|i| slots.eq_be_ri.entry_slot(i))
        .collect();
    let eq_kg_slot: Vec<SlotId> = (0..(1usize << slots.eq_kg_slot.vars))
        .map(|i| slots.eq_kg_slot.entry_slot(i))
        .collect();
    let eq_word_ri: Vec<SlotId> = (0..(1usize << slots.eq_word_ri.vars))
        .map(|i| slots.eq_word_ri.entry_slot(i))
        .collect();

    // Shared `uni_rho` low tables reused across every section.
    let rho_lo6 = &uni_rho[..BIT_VARS];
    let rho_hi20 = &uni_rho[BIT_VARS..];
    let eq_uni_rho_lo6 = vm.eq_table(rho_lo6);
    let eq_uni_rho_k3 = vm.eq_table(&uni_rho[BIT_VARS..SLOT_BIT_VARS]);
    let eq_uni_rho_slot3 = vm.eq_table(&uni_rho[SLOT_BIT_VARS..SLOT_BIT_VARS + 3]);
    let beta_0_rho = vm.tilde_beta_frob(0, &uni_rho[..SLOT_BIT_VARS]);

    // --------------------------------------------------------------------------------------------
    // 1. Parent Coprocessor 0: `SimdWordAndCo` (`S_BATCH`, 4096 words)
    // --------------------------------------------------------------------------------------------
    let batch_r_outer = SumcheckMap::deg3_chals(sc.batch_outer, 17);
    let lane_start = 17 - slots.batch_tau_l.len();
    let inner_rounds = 18 - slots.batch_tau_l.len();
    let batch_rho_step = SumcheckMap::deg2_chals(sc.batch_inner, inner_rounds);
    if let Wiring::Parent { irregular } = wiring {
        let r_j = &batch_r_outer[0..6];
        let r_i = &batch_r_outer[6..lane_start];
        let rho_lane = &batch_r_outer[lane_start..];

        vm.assert_zero_if_nz(SumcheckMap::deg2_init(sc.batch_outer));
        let eq_j = vm.eq_eval(&slots.batch_tau_j, r_j);
        let eq_i = if batch_sys.num_rows() == (1usize << slots.batch_tau_i.len()) {
            vm.eq_eval(&slots.batch_tau_i, r_i)
        } else {
            vm.eq_shifted_range(&slots.batch_tau_i, r_i, 0, 0, batch_sys.num_rows())
        };
        let eq_l = vm.eq_eval(&slots.batch_tau_l, rho_lane);
        let e_ji = vm.mul(eq_j, eq_i);
        let e_all = vm.mul(e_ji, eq_l);
        let [va, vb, vc] = slots.batch_finals;
        let q_fin = vm.fma(va, vb, vc);
        let exp_outer = vm.mul(e_all, q_fin);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.batch_outer, 17), exp_outer);

        let g = slots.batch_gamma;
        let g2 = vm.square(g);
        let eq_r_j = vm.eq_table(r_j);
        // Dense row/column tables no longer fit typical applications
        // beyond 256 rows. Smaller keys retain the original lowering.
        let wide = irregular || r_i.len() > 8;
        let eq_r_i = if wide { Vec::new() } else { vm.eq_table(r_i) };
        let mut const_terms_a = Vec::new();
        let mut const_terms_b = Vec::new();
        let mut batch_cbs_cache: HashMap<u64, SlotId> = HashMap::new();
        let mut i = 0;
        while i < batch_sys.num_rows() {
            let mut count = 1;
            if wide {
                while batch_sys.consts.get(i + count) == Some(&batch_sys.consts[i]) {
                    count += 1;
                }
            }
            let [ca, cb, cc] = batch_sys.consts[i];
            let sa = const_bit_sum_vm(&mut vm, ca, r_j, &eq_r_j, &mut batch_cbs_cache);
            let sb = const_bit_sum_vm(&mut vm, cb, r_j, &eq_r_j, &mut batch_cbs_cache);
            let sc_v = const_bit_sum_vm(&mut vm, cc, r_j, &eq_r_j, &mut batch_cbs_cache);
            let row_c = vm.dot(&[vm.one(), g, g2], &[sa, sb, sc_v]);
            if row_c != vm.zero() {
                const_terms_a.push(if wide { vm.eq_range_sum(r_i, i, count) } else { eq_r_i[i] });
                const_terms_b.push(row_c);
            }
            i += count;
        }
        let const_sum = if irregular {
            // Many nonadjacent rows use the same constant. Pay for
            // one multiplication per distinct coefficient.
            let mut groups = BTreeMap::<SlotId, Vec<SlotId>>::new();
            for (a, b) in const_terms_a.into_iter().zip(const_terms_b) {
                groups.entry(b).or_default().push(a);
            }
            let (a, b): (Vec<_>, Vec<_>) = groups.into_iter().map(|(b, a)| (b, vm.sum_xor(&a))).unzip();
            vm.dot(&a, &b)
        } else {
            vm.dot(&const_terms_a, &const_terms_b)
        };
        let inner_target = vm.dot(&[vm.one(), g, g2, vm.one()], &[va, vb, vc, const_sum]);
        vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.batch_inner), inner_target);

        // `eval_step_weight` grouped by `(word_idx, op)`.
        let rho_step_j = &batch_rho_step[..6];
        let rho_step_w = &batch_rho_step[6..];
        let side_g = [vm.one(), g, g2];
        let w_rho = if irregular {
            irregular_batch_weight(&mut vm, batch_sys, r_i, rho_step_w, r_j, rho_step_j, side_g)
        } else if wide {
            wide_batch_weight(&mut vm, batch_sys, r_i, rho_step_w, r_j, rho_step_j, side_g)
        } else {
            let eq_rho_w = vm.eq_table(rho_step_w);
            let mut op_sb_cache: HashMap<u32, SlotId> = HashMap::new();
            let mut by_wop: BTreeMap<(usize, u32), Vec<SlotId>> = BTreeMap::new();
            for i in 0..batch_sys.num_rows() {
                for side in 0..3usize {
                    let c_row = vm.mul(eq_r_i[i], side_g[side]);
                    for &term in batch_sys.row_terms(i, side) {
                        by_wop.entry((term.word_idx as usize, term.op)).or_default().push(c_row);
                    }
                }
            }
            let mut wa = Vec::with_capacity(by_wop.len());
            let mut wb = Vec::with_capacity(by_wop.len());
            for ((w_idx, op_packed), coeffs) in by_wop {
                let coeff = vm.sum_xor(&coeffs);
                let sb = if let Some(&cached) = op_sb_cache.get(&op_packed) {
                    cached
                } else {
                    let op = ShiftOp::unpack(op_packed).expect("valid batch op");
                    let v = vm.shift_bilinear(op, r_j, rho_step_j);
                    op_sb_cache.insert(op_packed, v);
                    v
                };
                let w_sb = vm.mul(eq_rho_w[w_idx], sb);
                wa.push(coeff);
                wb.push(w_sb);
            }
            vm.dot(&wa, &wb)
        };
        let exp_inner = vm.mul(w_rho, slots.batch_seg_val);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.batch_inner, inner_rounds), exp_inner);
    }

    // --------------------------------------------------------------------------------------------
    // 2. Parent Coprocessor 1: `KeccakCo`. The layers are `KeccakGkrLayout`'s; here, on its mirrors,
    //    the top claim (`eq` weights) and the input reduction's `mu` factor.
    // --------------------------------------------------------------------------------------------
    if parent {
        let r0 = &slots.keccak_r0;
        // The top claim: `mu = eq(r0[11..15])`, value `top + sum_{z in RC} eq(r0[..11], z)` (`kappa = 1`).
        let eq_places = vm.eq_table(&r0[11..15]);
        for (&m, &e) in slots.kg_top_mu.iter().zip(&eq_places) {
            vm.assert_eq_if_nz(m, e);
        }
        let rc = dsig_keccak_gkr::layer_rcs(dsig_keccak_gkr::Variant::TurboShake12, KECCAK_GKR_LAYERS)[0];
        let iota_terms: Vec<SlotId> = (0..64).filter(|z| rc >> z & 1 == 1).map(|z| vm.eq_at_index(&r0[..11], z)).collect();
        let iota = vm.sum_xor(&iota_terms);
        let top_value = vm.xor(slots.keccak_top, iota);
        vm.assert_eq_if_nz(slots.kg_top_value, top_value);
        // The top layer's end: `END_0 == w(rho_x) * F_0`, `w` the top claim's weights `eq(r0[..11])`
        // on the `1600` state positions: `eq(z part) * sum_{lane < 25} eq(lane part)`.
        let rho_x0 = SumcheckMap::deg3m_chals(sc.keccak_pos[0], 11);
        let w_z = vm.eq_eval(&r0[..6], &rho_x0[..6]);
        let w_lanes = vm.eq_shifted_range(&r0[6..11], &rho_x0[6..11], 0, 0, 25);
        let w0 = vm.mul(w_z, w_lanes);
        let end0 = vm.mul(w0, slots.kg_top_f);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.keccak_pos[0], 11), end0);
        // The input reduction's factor: `F_in = mu~(rho[11..15]) * below`.
        let rho_in = SumcheckMap::deg2_chals(sc.keccak_in, KECCAK_IN_ROUNDS);
        let eq_in = vm.eq_table(&rho_in[11..]);
        let mu_at = vm.dot(&slots.kg_last_mu, &eq_in);
        let f_in = vm.mul(mu_at, slots.keccak_below);
        vm.assert_eq_if_nz(slots.kg_f_in, f_in);
    }

    // --------------------------------------------------------------------------------------------
    // 3. Parent Coprocessor 2: `SelfShoutCo` (`canopy`, `canopy_q`, `log_k=18, log_n=12, val_bits=6, Base4`)
    // --------------------------------------------------------------------------------------------
    let ss_r_k = SumcheckMap::deg2_chals(sc.ss_k, STEP_CANOPY_LOG_K);
    let ss_zp = SumcheckMap::deg3_chals(sc.ss_oh, STEP_CANOPY_DV + STEP_CANOPY_LOG_N);
    let ss_rho_q = SumcheckMap::deg2_chals(sc.ss_lin, 7 + STEP_CANOPY_LOG_N);
    if parent {
        // `k_rounds`: init == `ss_read`, final == `ss_t_val * ss_e_val`.
        vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.ss_k), slots.ss_read);
        let k_rhs = vm.mul(slots.ss_t_val, slots.ss_e_val);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.ss_k, STEP_CANOPY_LOG_K), k_rhs);

        // `prod_rounds` (deg-(d+1) in `alg_aux`, mirrored to `ss_prod_final_eval` + `ss_prod_r_i`):
        let eq_ti_ri = vm.eq_eval(&slots.ss_tau_i, &slots.ss_prod_r_i);
        let prod_f = vm.prod(&slots.ss_prod_finals);
        let prod_rhs = vm.mul(eq_ti_ri, prod_f);
        vm.assert_eq_if_nz(slots.ss_prod_final_eval, prod_rhs);

        // `one_hot` (deg-3, `d = STEP_CANOPY_D = 9`, `dv = STEP_CANOPY_DV = 4`):
        vm.assert_zero_if_nz(SumcheckMap::deg2_init(sc.ss_oh));
        let z_m = &ss_zp[..STEP_CANOPY_DV];
        let z_i = &ss_zp[STEP_CANOPY_DV..];
        let e_m = vm.eq_shifted_range(&slots.ss_tau_m, z_m, 0, 0, STEP_CANOPY_D);
        let e_i = vm.eq_eval(&slots.ss_tau_i2, z_i);
        let e_oh = vm.mul(e_m, e_i);
        let oh_p = vm.one_hot_poly(&slots.ss_oh_finals, slots.ss_beta);
        let oh_rhs = vm.mul(e_oh, oh_p);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.ss_oh, STEP_CANOPY_DV + STEP_CANOPY_LOG_N), oh_rhs);

        // `lin_rounds` (`qv = 7 + 12 = 19`):
        let g = slots.ss_gamma;
        let lin_len = 1 + STEP_CANOPY_D + 6;
        let mut g_pows = Vec::with_capacity(lin_len);
        let mut gp = vm.one();
        for _ in 0..lin_len {
            g_pows.push(gp);
            gp = vm.mul(gp, g);
        }
        let mut lin_vals = Vec::with_capacity(lin_len);
        lin_vals.push(slots.ss_read);
        lin_vals.extend_from_slice(&slots.ss_prod_finals);
        lin_vals.extend_from_slice(&slots.ss_oh_finals);
        let lin_target = vm.dot(&g_pows, &lin_vals);
        vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.ss_lin), lin_target);

        // Factored `SelfShoutCo::weight_eval` (`vals = 64`, `d = STEP_CANOPY_D`, `ind_col = 64 + 4*m + u`, `addr_col = 64 + 4*d + b`).
        let rho_col6 = &ss_rho_q[..6];
        let rho_col_hi = ss_rho_q[6];
        let rho_row = &ss_rho_q[7..];

        let eq_ti_row = vm.eq_eval(&slots.ss_tau_i, rho_row);
        let eq_tj_col = vm.eq_eval(&slots.ss_tau_j, rho_col6);
        let w_val_raw = vm.mul(eq_ti_row, eq_tj_col);
        let w_val = vm.mul_one_xor(w_val_raw, rho_col_hi);

        let eq_col_lo = vm.eq_table(rho_col6); // 64 entries (`0..54` cover cols `64..118`!)
        let mut prod_a = Vec::with_capacity(STEP_CANOPY_D);
        let mut prod_b = Vec::with_capacity(STEP_CANOPY_D);
        for m in 0..STEP_CANOPY_D {
            let eq_m = vm.eq_table(&ss_r_k[2 * m..2 * m + 2]);
            let col = vm.dot(&eq_m, &eq_col_lo[4 * m..4 * m + 4]);
            prod_a.push(g_pows[1 + m]);
            prod_b.push(col);
        }
        let prod_cols = vm.dot(&prod_a, &prod_b);

        let eq_zm = vm.eq_table(z_m);
        let mut oh_a = Vec::with_capacity(6);
        let mut oh_b = Vec::with_capacity(6);
        for c_idx in 0..6usize {
            let cols_c: Vec<SlotId> = (0..STEP_CANOPY_D)
                .map(|m| {
                    if c_idx < 4 {
                        eq_col_lo[4 * m + c_idx]
                    } else {
                        eq_col_lo[4 * STEP_CANOPY_D + 2 * m + (c_idx - 4)]
                    }
                })
                .collect();
            let col = vm.dot(&eq_zm[..STEP_CANOPY_D], &cols_c);
            oh_a.push(g_pows[1 + STEP_CANOPY_D + c_idx]);
            oh_b.push(col);
        }
        let oh_cols = vm.dot(&oh_a, &oh_b);

        let eq_ri_row = vm.eq_eval(&slots.ss_prod_r_i, rho_row);
        let eq_zi_row = vm.eq_eval(z_i, rho_row);
        let hi_sum = vm.dot(&[eq_ri_row, eq_zi_row], &[prod_cols, oh_cols]);
        let w_ss = vm.fma(rho_col_hi, hi_sum, w_val);
        let lin_rhs = vm.mul(w_ss, slots.ss_value);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.ss_lin, 7 + STEP_CANOPY_LOG_N), lin_rhs);
        #[cfg(test)]
        eprintln!("[VM-PROF] after 1..3 (batch+keccak+canopy): {}", vm.usage_summary());
    }

    // --------------------------------------------------------------------------------------------
    // 4. Parent Coprocessor 3: `UnifiedStepCo`
    // --------------------------------------------------------------------------------------------
    // 4a. Merged ragged degree-3 outer sumcheck (`5` word regions + `6` binext regions).
    {
        let w_max = spec.max_outer_vars();
        vm.assert_zero_if_nz(SumcheckMap::deg2_init(sc.uni_outer));
        let eq_all = vm.eq_eval(&slots.uni_tau_outer, &uni_r_outer);
        let mut suf_1_r = vec![vm.one(); w_max + 1];
        for q in (0..w_max).rev() {
            let next = suf_1_r[q + 1];
            suf_1_r[q] = vm.mul_one_xor(next, uni_r_outer[q]);
        }
        let mut ap = vm.one();
        let mut a_terms = Vec::with_capacity(spec.word_regions.len() + spec.binext_regions.len());
        let mut b_terms = Vec::with_capacity(spec.word_regions.len() + spec.binext_regions.len());
        for (m, reg) in spec.word_regions.iter().enumerate() {
            let [va, vb, vc] = slots.uni_word_finals[m];
            let qv = vm.fma(va, vb, vc);
            let coef = vm.mul(ap, suf_1_r[reg.outer_vars()]);
            a_terms.push(coef);
            b_terms.push(qv);
            ap = vm.mul(ap, slots.uni_alpha_outer);
        }
        for (mb, reg) in spec.binext_regions.iter().enumerate() {
            let [va, vb, vc] = slots.uni_be_finals[mb];
            let qv = vm.fma(va, vb, vc);
            let coef = vm.mul(ap, suf_1_r[reg.outer_vars()]);
            a_terms.push(coef);
            b_terms.push(qv);
            ap = vm.mul(ap, slots.uni_alpha_outer);
        }
        let sum_q = vm.dot(&a_terms, &b_terms);
        let exp_outer = vm.mul(eq_all, sum_q);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.uni_outer, w_max), exp_outer);
    }

    // 4b. `BinExtShoutSpec` (`log_k = 16, log_n = 17, d = 8 == 2^3, dv = 3`).
    let bs_spec = spec.bshout.as_ref().expect("step bshout spec");
    let bs_r_k = SumcheckMap::deg2_chals(sc.bshout_k, bs_spec.log_k);
    let bs_zp = SumcheckMap::deg3_chals(sc.bshout_oh, STEP_BSHOUT_DV + bs_spec.log_n);
    let bs_ind_target = {
        vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.bshout_k), slots.bs_read);
        let k_rhs = vm.mul(slots.bs_t_val, slots.bs_e_val);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.bshout_k, bs_spec.log_k), k_rhs);

        let eq_ti_ri = vm.eq_eval(&slots.bs_tau_i, &slots.bs_prod_r_i);
        let prod_f = vm.prod(&slots.bs_prod_finals);
        let prod_rhs = vm.mul(eq_ti_ri, prod_f);
        vm.assert_eq_if_nz(slots.bs_prod_final_eval, prod_rhs);

        vm.assert_zero_if_nz(SumcheckMap::deg2_init(sc.bshout_oh));
        let z_m = &bs_zp[..STEP_BSHOUT_DV];
        let z_i = &bs_zp[STEP_BSHOUT_DV..];
        // `STEP_BSHOUT_D == 8 == 2^STEP_BSHOUT_DV`: full `eq_eval` over all `d` digits.
        let m_dot = if STEP_BSHOUT_D == (1usize << STEP_BSHOUT_DV) {
            vm.eq_eval(&slots.bs_tau_m, z_m)
        } else {
            vm.eq_shifted_range(&slots.bs_tau_m, z_m, 0, 0, STEP_BSHOUT_D)
        };
        let e_i = vm.eq_eval(&slots.bs_tau_i2, z_i);
        let e_oh = vm.mul(m_dot, e_i);
        let oh_p = vm.one_hot_poly(&slots.bs_oh_finals, slots.bs_beta);
        let oh_rhs = vm.mul(e_oh, oh_p);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.bshout_oh, STEP_BSHOUT_DV + bs_spec.log_n), oh_rhs);

        let ind_len = STEP_BSHOUT_D + 6;
        let mut gp_vec = Vec::with_capacity(ind_len);
        let mut gp = vm.one();
        for _ in 0..ind_len {
            gp_vec.push(gp);
            gp = vm.mul(gp, slots.bs_gamma_ind);
        }
        let mut vals = Vec::with_capacity(ind_len);
        vals.extend_from_slice(&slots.bs_prod_finals);
        vals.extend_from_slice(&slots.bs_oh_finals);
        vm.dot(&gp_vec, &vals)
    };

    // 4c. `RingFrobGkrSpec` (`5` layers `[1, 2, 3, 5, 10, 20]`).
    let rf_spec = spec.ring_frob.as_ref().expect("step ring_frob spec");
    let rf_r0 = SumcheckMap::deg2_chals(sc.rf_sc0, RF_I_VARS);
    let rf_r5: Vec<SlotId>;
    let rf_linear_target = {
        vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.rf_sc0), slots.rf_w_eval);
        let f0_rhs = vm.mul(slots.rf_c_val, slots.rf_p_val);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.rf_sc0, RF_I_VARS), f0_rhs);

        // `c_val == sum_{m=0..4} s_res[m] * sum_{b=0..4} eq(r0[6..9], b) * t_tab[(m + 5 - b) % 5]`.
        let eq_r0_hi = vm.eq_table(&rf_r0[6..9]);
        let mut t_mixes = Vec::with_capacity(5);
        for m in 0..5usize {
            let t_rot: Vec<SlotId> = (0..5usize).map(|b| slots.rf_t_tab[(m + 5 - b) % 5]).collect();
            t_mixes.push(vm.dot(&eq_r0_hi[..5], &t_rot));
        }
        let c_check = vm.dot(&slots.rf_s_res, &t_mixes);
        vm.assert_eq_if_nz(slots.rf_c_val, c_check);

        let mut cur_r = rf_r0.clone();
        let mut cur_vals = vec![slots.rf_p_val];
        for d in 0..5usize {
            let n_out = RF_LAYER_WIRES[d];
            let n_in = RF_LAYER_WIRES[d + 1];
            let n_pairs = n_in / 2;
            let has_pass = (n_in & 1) == 1;
            let gamma = if n_out > 1 { slots.rf_layer_gammas[d - 1] } else { vm.one() };
            let mut g_pows = Vec::with_capacity(n_out);
            let mut gp = vm.one();
            for _ in 0..n_out {
                g_pows.push(gp);
                gp = vm.mul(gp, gamma);
            }
            let claim_d = vm.dot(&g_pows, &cur_vals);
            vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.rf_layers[d]), claim_d);

            let next_r = SumcheckMap::deg3_chals(sc.rf_layers[d], RF_I_VARS);
            let fins = &slots.rf_layer_finals[d];
            let mut rhs_a = Vec::with_capacity(n_out);
            let mut rhs_b = Vec::with_capacity(n_out);
            for p in 0..n_pairs {
                let prod_p = vm.mul(fins[2 * p], fins[2 * p + 1]);
                rhs_a.push(g_pows[p]);
                rhs_b.push(prod_p);
            }
            if has_pass {
                rhs_a.push(g_pows[n_pairs]);
                rhs_b.push(fins[2 * n_pairs]);
            }
            let rhs_inner = vm.dot(&rhs_a, &rhs_b);
            let eq_rn = vm.eq_eval(&cur_r, &next_r);
            let exp_fd = vm.mul(eq_rn, rhs_inner);
            vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.rf_layers[d], RF_I_VARS), exp_fd);

            cur_r = next_r;
            cur_vals = fins.clone();
        }
        rf_r5 = cur_r;

        // `compute_linear_target`
        let mut bp_vec = Vec::with_capacity(12);
        let mut bp = vm.one();
        for _ in 0..12 {
            bp_vec.push(bp);
            bp = vm.mul(bp, slots.rf_beta_rf);
        }
        let mut bf_vec = Vec::with_capacity(RF_WORD_VARS);
        let mut bf = vm.one();
        for _ in 0..RF_WORD_VARS {
            bf_vec.push(bf);
            bf = vm.mul(bf, slots.rf_beta_f);
        }
        let f_batch = vm.dot(&bf_vec, &cur_vals);
        let bf_sum = vm.geom_sum(slots.rf_beta_f, RF_WORD_VARS);
        let eq_r5_320 = vm.eq_range_sum(&rf_r5, 0, RF_FROB_COUNT);
        let f_shifted = vm.fma(eq_r5_320, bf_sum, f_batch);

        let mut t_vals = Vec::with_capacity(12);
        t_vals.push(slots.rf_w_eval);
        t_vals.extend_from_slice(&slots.rf_t_tab);
        t_vals.extend_from_slice(&slots.rf_s_res);
        t_vals.push(f_shifted);
        vm.dot(&bp_vec, &t_vals)
    };

    // 4d. `Radix4FftGkrSpec` (`5` layers, `35` deg-4 monomial rounds).
    let fg_spec = spec.fft_gkr.as_ref().expect("step fft_gkr spec");
    let (r4fft_r_coeffs, r4fft_coeffs_val) = {
        let subs = Subspaces::coset(STEP_D0, STEP_WORD_VARS + 1);
        let mut r_cur = slots.r4fft_r0.clone();
        let mut v_cur = slots.r4fft_cw_val;
        for l in 0..STEP_R4FFT_LAYERS {
            let s0 = 2 * l;
            let q_bits = STEP_D_FINAL - s0 - 2;
            let step0 = STEP_TOTAL_FOLDS + s0;
            let step1 = step0 + 1;
            let r_u0 = r_cur[0];
            let r_u1 = r_cur[1];
            let r_j = &r_cur[2..2 + q_bits];
            let r_b = &r_cur[2 + q_bits..STEP_D_FINAL];

            vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.r4fft_layers[l]), v_cur);
            let rho_j = SumcheckMap::deg4_chals(sc.r4fft_layers[l], q_bits);

            let basis0 = subs.step_basis(step0);
            let basis1 = subs.step_basis(step1);
            let b0_hi: Vec<SlotId> = (0..q_bits).map(|u| vm.const_gf64(basis0[u + 1])).collect();
            let b1_lo: Vec<SlotId> = (0..q_bits).map(|u| vm.const_gf64(basis1[u])).collect();
            let a_dot = vm.dot(&rho_j, &b0_hi);
            let o0 = vm.const_gf64(subs.twiddle(step0, 0));
            let a_val = vm.sum_xor(&[r_u0, a_dot, o0]);
            let b_dot = vm.dot(&rho_j, &b1_lo);
            let o1 = vm.const_gf64(subs.twiddle(step1, 0));
            let b_val = vm.xor(b_dot, o1);
            let k_c = vm.const_gf64(basis0[0]);
            let u1_k = vm.mul(r_u1, k_c);
            let b_u1 = vm.xor(b_val, r_u1);
            let a_u1k = vm.xor(a_val, u1_k);
            let b_plus_1 = vm.xor_one(b_val);
            let c11 = vm.dot(&[a_val, u1_k], &[b_u1, b_plus_1]);

            let [v00, v01, v10, v11] = slots.r4fft_layer_finals[l];
            let inner = vm.dot(&[vm.one(), b_u1, a_u1k, c11], &[v00, v01, v10, v11]);
            let eq_rj = vm.eq_eval(r_j, &rho_j);
            let exp_fin = vm.mul(eq_rj, inner);
            vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.r4fft_layers[l], q_bits), exp_fin);

            let [beta0, beta1] = slots.r4fft_betas[l];
            let d01 = vm.xor(v00, v01);
            let lo = vm.fma(beta0, d01, v00);
            let d23 = vm.xor(v10, v11);
            let hi = vm.fma(beta0, d23, v10);
            let dlh = vm.xor(lo, hi);
            v_cur = vm.fma(beta1, dlh, lo);

            let mut next_r = Vec::with_capacity(STEP_D_FINAL);
            next_r.extend_from_slice(&rho_j);
            next_r.push(beta0);
            next_r.push(beta1);
            next_r.extend_from_slice(r_b);
            r_cur = next_r;
        }
        let r_coeffs: Vec<SlotId> = (0..STEP_FINAL_VARS).map(|k| r_cur[STEP_D_FINAL - 1 - k]).collect();
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4a..4d (outer+bshout+rf+r4fft): {}", vm.usage_summary());
        (r_coeffs, v_cur)
    };

    // 4f. Inner sumcheck batching powers (`alpha_in^k`) and scalar target (`uni_inner` init).
    let mut a_cur = vm.one();
    let mut next_a = |vm: &mut EvalVmBuilder| -> SlotId {
        let v = a_cur;
        a_cur = vm.mul(a_cur, slots.uni_alpha_in);
        v
    };
    // Packed boundary claims enter the joint mix separately, so the
    // first view-local region starts at scale one.
    let sc_prior: Option<[SlotId; 5]> = parent.then(|| core::array::from_fn(|_| next_a(&mut vm)));
    let sc_word: Vec<SlotId> = (0..spec.word_regions.len()).map(|_| next_a(&mut vm)).collect();
    let sc_be: Vec<SlotId> = (0..spec.binext_regions.len()).map(|_| next_a(&mut vm)).collect();
    let sc_link = next_a(&mut vm);
    let sc_bs_arena = next_a(&mut vm);
    let sc_bs_val = next_a(&mut vm);
    let sc_bs_ind = next_a(&mut vm);
    let sc_rf = next_a(&mut vm);
    let sc_fft_cw = next_a(&mut vm);
    let sc_fft_coeffs = next_a(&mut vm);
    let sc_tr = next_a(&mut vm);
    let sc_sq = if spec.squeeze.is_some() { Some(next_a(&mut vm)) } else { None };

    let eq_r_outer_j = vm.eq_table(&uni_r_outer[..BIT_VARS]);
    let gw = slots.uni_gamma_w;
    let gw2 = vm.square(gw);
    let gbe = slots.uni_gamma_be;
    let gbe2 = vm.square(gbe);
    let gbe3 = vm.mul(gbe2, gbe);

    let eq_tr = vm.eq_table(&slots.uni_tau_r);
    let eq_tp = vm.eq_table(&slots.uni_tau_p);

    let ts_spec = spec.transcript.as_ref().expect("step transcript spec");
    let zeta = slots.uni_tr_zeta;
    let eta = slots.uni_tr_eta;
    let z5 = vm.pow_ext(zeta, 5);
    let z16 = vm.pow_ext(zeta, 16);

    let uni_target = {
        let mut target_a = Vec::with_capacity(32);
        let mut target_b = Vec::with_capacity(32);

        // 5 prior claim values.
        let prior_vals = [
            slots.batch_seg_val,
            slots.keccak_top,
            slots.keccak_below,
            slots.ss_t_val,
            slots.ss_value,
        ];
        if let Some(sc_prior) = sc_prior {
            target_a.extend(sc_prior);
            target_b.extend(prior_vals);
        }

        // Word regions (`va ^ gw*vb ^ gw^2*vc ^ const_sum`), grouped by `(active_start, active_count) -> side -> const_val`!
        let mut word_cbs_cache: HashMap<u64, SlotId> = HashMap::new();
        for (m, reg) in spec.word_regions.iter().enumerate() {
            let rv = reg.row_vars();
            let eq_ri = if rv == slots.eq_word_ri.vars {
                eq_word_ri.clone()
            } else {
                vm.eq_table(&uni_r_outer[BIT_VARS..BIT_VARS + rv])
            };
            let r_lane = &uni_r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
            let mut by_range: BTreeMap<(usize, usize), [BTreeMap<u64, Vec<SlotId>>; 3]> = BTreeMap::new();
            for (i, row) in reg.rows.iter().enumerate() {
                if row.active_count == 0 {
                    continue;
                }
                for (side, &cv) in [row.a.constant, row.b.constant, row.c.constant].iter().enumerate() {
                    if cv != 0 {
                        by_range
                            .entry((row.active_start, row.active_count))
                            .or_insert_with(|| [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()])[side]
                            .entry(cv)
                            .or_default()
                            .push(eq_ri[i]);
                    }
                }
            }
            let mut cs_a = Vec::with_capacity(by_range.len());
            let mut cs_b = Vec::with_capacity(by_range.len());
            for ((start, cnt), side_maps) in by_range {
                let mut s_vals = [vm.zero(); 3];
                for (side, by_c) in side_maps.into_iter().enumerate() {
                    let mut ca = Vec::with_capacity(by_c.len());
                    let mut cb = Vec::with_capacity(by_c.len());
                    for (cv, eis) in by_c {
                        let e_sum = vm.sum_xor(&eis);
                        if e_sum != vm.zero() {
                            let cbs = const_bit_sum_vm(&mut vm, cv, &uni_r_outer[..BIT_VARS], &eq_r_outer_j, &mut word_cbs_cache);
                            ca.push(e_sum);
                            cb.push(cbs);
                        }
                    }
                    s_vals[side] = vm.dot(&ca, &cb);
                }
                let rc = vm.dot(&[vm.one(), gw, gw2], &s_vals);
                if rc != vm.zero() {
                    cs_a.push(vm.eq_range_sum(r_lane, start, cnt));
                    cs_b.push(rc);
                }
            }
            let const_sum = vm.dot(&cs_a, &cs_b);
            let [va, vb, vc] = slots.uni_word_finals[m];
            let reg_t = vm.dot(&[vm.one(), gw, gw2, vm.one()], &[va, vb, vc, const_sum]);
            target_a.push(sc_word[m]);
            target_b.push(reg_t);
        }

        // BinExt regions (`va ^ gbe*vb ^ gbe^2*vc ^ const_sum`), grouped by `(active_start, active_count) -> side -> const_val`!
        for (m, reg) in spec.binext_regions.iter().enumerate() {
            let rv = reg.row_vars();
            let eq_ri = if rv == slots.eq_be_ri.vars {
                eq_be_ri.clone()
            } else {
                vm.eq_table(&uni_r_outer[..rv])
            };
            let r_lane = &uni_r_outer[rv..rv + reg.lane_vars];
            let mut by_range: BTreeMap<(usize, usize), [BTreeMap<[u64; 5], Vec<SlotId>>; 3]> = BTreeMap::new();
            for (i, row) in reg.rows.iter().enumerate() {
                if row.active_count == 0 {
                    continue;
                }
                for (side, &cv) in [row.a.constant, row.b.constant, row.c.constant].iter().enumerate() {
                    if cv != BinExt::ZERO {
                        let key = [cv.0[0].0, cv.0[1].0, cv.0[2].0, cv.0[3].0, cv.0[4].0];
                        by_range
                            .entry((row.active_start, row.active_count))
                            .or_insert_with(|| [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()])[side]
                            .entry(key)
                            .or_default()
                            .push(eq_ri[i]);
                    }
                }
            }
            let mut cs_a = Vec::with_capacity(by_range.len());
            let mut cs_b = Vec::with_capacity(by_range.len());
            for ((start, cnt), side_maps) in by_range {
                let mut s_vals = [vm.zero(); 3];
                for (side, by_c) in side_maps.into_iter().enumerate() {
                    let mut ca = Vec::with_capacity(by_c.len());
                    let mut cb = Vec::with_capacity(by_c.len());
                    for (key, eis) in by_c {
                        let e_sum = vm.sum_xor(&eis);
                        if e_sum != vm.zero() {
                            let cv = BinExt(key.map(GF2_64));
                            ca.push(e_sum);
                            cb.push(vm.const_ext(cv));
                        }
                    }
                    s_vals[side] = vm.dot(&ca, &cb);
                }
                let rc = vm.dot(&[vm.one(), gbe, gbe2], &s_vals);
                if rc != vm.zero() {
                    cs_a.push(vm.eq_range_sum(r_lane, start, cnt));
                    cs_b.push(rc);
                }
            }
            let const_sum = vm.dot(&cs_a, &cs_b);
            let [va, vb, vc] = slots.uni_be_finals[m];
            let reg_t = vm.dot(&[vm.one(), gbe, gbe2, vm.one()], &[va, vb, vc, const_sum]);
            target_a.push(sc_be[m]);
            target_b.push(reg_t);
        }

        // Dynamic public statement words (`GF2_64` embedding in `parent_stmt_ext_slots`).
        let dyn_sum = if parent {
            vm.dot(&eq_tr[..STEP_STMT_WORDS], &slots.parent_stmt_ext_slots)
        } else {
            let pins: Vec<_> = (0..spec.dynamic_positions.len()).map(|i| pin_slot(slots, i)).collect();
            vm.dot(&eq_tr[..pins.len()], &pins)
        };
        let sc_dyn = vm.mul(sc_link, slots.uni_beta_f);
        target_a.push(sc_dyn);
        target_b.push(dyn_sum);

        // `BinExtShout`, `RingFrobGkr`, `Radix4FftGkr`.
        target_a.extend_from_slice(&[sc_bs_arena, sc_bs_val, sc_bs_ind, sc_rf, sc_fft_cw, sc_fft_coeffs]);
        target_b.extend_from_slice(&[
            slots.bs_t_val,
            slots.bs_read,
            bs_ind_target,
            rf_linear_target,
            slots.r4fft_cw_val,
            r4fft_coeffs_val,
        ]);

        // `TranscriptCheckSpec::eval_public_target` (word duplex: `C_const ^ C_pad`).
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4f-regions (before tr_pub): {}", vm.usage_summary());
        let c_const = if ts_spec.const_words_table.is_some() {
            vm.zero()
        } else {
            let mut ca = Vec::new();
            let mut cb = Vec::new();
            for (off, words) in &ts_spec.const_runs {
                for (i, &w) in words.iter().enumerate() {
                    if w != 0 {
                        ca.push(vm.pow_ext(zeta, (*off + i) as u64));
                        cb.push(vm.const_gf64(GF2_64(w)));
                    }
                }
            }
            vm.dot(&ca, &cb)
        };

        let top_gsum = vm.geom_sum(z16, ts_spec.t_calls);
        let eta_top = vm.mul(eta, top_gsum);
        let c_top_w = vm.const_gf64(GF2_64(PAD_TOP_WORD));
        let c_dom_w = vm.const_gf64(GF2_64(DOMAIN_DUPLEX as u64));
        let mut dom_lo_terms = Vec::with_capacity(ts_spec.pad_runs.len());
        let mut dom_hi_terms = Vec::with_capacity(ts_spec.pad_runs.len());
        for r in &ts_spec.pad_runs {
            let base = if r.k_words < BLOCK_WORDS {
                vm.pow_ext(zeta, (16 * r.p_start + r.k_words) as u64)
            } else {
                vm.pow_ext(z16, r.p_start as u64)
            };
            let term = if r.count == 1 {
                base
            } else {
                let step = vm.pow_ext(z16, r.p_stride as u64);
                let gs = vm.geom_sum(step, r.count);
                vm.mul(base, gs)
            };
            if r.k_words < BLOCK_WORDS {
                dom_lo_terms.push(term);
            } else {
                dom_hi_terms.push(term);
            }
        }
        let dom_lo = vm.sum_xor(&dom_lo_terms);
        let dom_hi = vm.sum_xor(&dom_hi_terms);
        let dom_inner = vm.fma(eta, dom_hi, dom_lo);
        let tr_pub_target = vm.dot(&[vm.one(), c_top_w, c_dom_w], &[c_const, eta_top, dom_inner]);

        target_a.push(sc_tr);
        target_b.push(tr_pub_target);

        let uni_target = vm.dot(&target_a, &target_b);
        if parent {
            vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.uni_inner), uni_target);
        }
        #[cfg(test)]
        eprintln!(
            "[VM-PROF] after 4f (uni_inner_init; pad_runs={} wit_spans={}): {}",
            ts_spec.pad_runs.len(),
            ts_spec.witness_spans.len(),
            vm.usage_summary()
        );
        uni_target
    };

    // 4g. Full analytical whole-table weight `W_total(uni_rho)` (`uni_inner` final == `w_total * uni_table_val`).
    let w_total = {
        let mut w_terms: Vec<SlotId> = Vec::with_capacity(32);

        // (i) 5 prior claims weights (`sc_prior[i] * seg_sel * eq_eval(z_local, rho_local)`).
        if let Some(sc_prior) = sc_prior {
            // Prior 0: `batch` (`batch_rho_step || batch_r_outer[lane_start..]`)
            let mut z0 = Vec::with_capacity(18);
            z0.extend_from_slice(&batch_rho_step);
            z0.extend_from_slice(&batch_r_outer[lane_start..]);
            let eq0 = vm.eq_eval(&z0, &uni_rho[..18]);
            let sel0 = seg_selector_eq(&mut vm, layout, segs.batch, &uni_rho);
            let s0 = vm.mul(sc_prior[0], sel0);
            w_terms.push(vm.mul(s0, eq0));

            // Prior 1: `keccak` Output (`keccak_r0[11 + log_k_inst] || 1`)
            let k_in_vars = 11 + STEP_KECCAK_LOG_INSTANCES;
            let sel_k = seg_selector_eq(&mut vm, layout, segs.keccak, &uni_rho);
            let eq1_lo = vm.eq_eval(&slots.keccak_r0, &uni_rho[..k_in_vars]);
            let eq1_h = vm.mul(eq1_lo, uni_rho[k_in_vars]);
            let s1 = vm.mul(sc_prior[1], sel_k);
            w_terms.push(vm.mul(s1, eq1_h));

            // Prior 2: `keccak` Input (the input reduction's positions and places, the last layer's packs, `0`)
            let mut z2 = SumcheckMap::deg2_chals(sc.keccak_in, KECCAK_IN_ROUNDS);
            z2.extend_from_slice(&SumcheckMap::gruen_chals(sc.keccak_pack[KECCAK_GKR_LAYERS - 1], KECCAK_PACK_ROUNDS));
            let eq2_lo = vm.eq_eval(&z2, &uni_rho[..k_in_vars]);
            let eq2_h = vm.mul_one_xor(eq2_lo, uni_rho[k_in_vars]);
            let s2 = vm.mul(sc_prior[2], sel_k);
            w_terms.push(vm.mul(s2, eq2_h));

            // Prior 3: `canopy` arena (`ss_tau_j[val_bits] || ss_r_k[log_k]`)
            let c_vars = STEP_CANOPY_VAL_BITS + STEP_CANOPY_LOG_K;
            let mut z3 = Vec::with_capacity(c_vars);
            z3.extend_from_slice(&slots.ss_tau_j);
            z3.extend_from_slice(&ss_r_k);
            let eq3 = vm.eq_eval(&z3, &uni_rho[..c_vars]);
            let sel3 = seg_selector_eq(&mut vm, layout, segs.canopy, &uni_rho);
            let s3 = vm.mul(sc_prior[3], sel3);
            w_terms.push(vm.mul(s3, eq3));

            // Prior 4: `canopy_q` (`ss_rho_q[19]`)
            let eq4 = vm.eq_eval(&ss_rho_q, &uni_rho[..19]);
            let sel4 = seg_selector_eq(&mut vm, layout, segs.canopy_q, &uni_rho);
            let s4 = vm.mul(sc_prior[4], sel4);
            w_terms.push(vm.mul(s4, eq4));
        }

        // (ii) 5 word regions weights (`StructuredWordCo::eval_region_weight` + `b_cross`, grouped by destination key!).
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4g(i) (priors): {}", vm.usage_summary());
        let r_word_j = &uni_r_outer[..BIT_VARS];
        let mut word_sb_cache: HashMap<u32, SlotId> = HashMap::new();
        for (m, reg) in spec.word_regions.iter().enumerate() {
            let rv = reg.row_vars();
            let eq_ri = if rv == slots.eq_word_ri.vars {
                eq_word_ri.clone()
            } else {
                vm.eq_table(&uni_r_outer[BIT_VARS..BIT_VARS + rv])
            };
            let r_lane = &uni_r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
            let seg_w = eval_word_region_weight_vm(
                &mut vm,
                reg,
                r_word_j,
                &eq_ri,
                r_lane,
                &uni_rho[..reg.segment_vars()],
                gw,
                gw2,
                &mut word_sb_cache,
            );
            let sel = seg_selector_eq(&mut vm, layout, reg.seg, &uni_rho);
            let sc_sel = vm.mul(sc_word[m], sel);
            w_terms.push(vm.mul(sc_sel, seg_w));
            #[cfg(test)]
            eprintln!("[VM-PROF]   word_reg[{m}] (rows={}): {}", reg.rows.len(), vm.usage_summary());

            // Cross-segment `B` mask terms (if any), grouped by `(bc.seg, bc.word_vars, bc.lane_vars, bc.word_idx, bc.lane_base, bc.op, active_start, active_count)`.
            let mut cross_groups: BTreeMap<(usize, usize, usize, u32, usize, u32, usize, usize), Vec<SlotId>> = BTreeMap::new();
            for (i, row) in reg.rows.iter().enumerate() {
                if let Some(bc) = row.b_cross {
                    if row.active_count > 0 {
                        cross_groups
                            .entry((
                                bc.seg.0,
                                bc.word_vars,
                                bc.lane_vars,
                                bc.word_idx,
                                bc.lane_base,
                                bc.op.pack(),
                                row.active_start,
                                row.active_count,
                            ))
                            .or_default()
                            .push(eq_ri[i]);
                    }
                }
            }
            if !cross_groups.is_empty() {
                let sc_g = vm.mul(sc_word[m], gw);
                let mut ca = Vec::with_capacity(cross_groups.len());
                let mut cb = Vec::with_capacity(cross_groups.len());
                for ((seg_id, wv, lv, w_idx, l_base, op_p, a_start, a_cnt), eis) in cross_groups {
                    let e_sum = vm.sum_xor(&eis);
                    let bc_sel = seg_selector_eq(&mut vm, layout, SegId(seg_id), &uni_rho);
                    let rho_bc_w = &uni_rho[BIT_VARS..BIT_VARS + wv];
                    let rho_bc_lane = &uni_rho[BIT_VARS + wv..BIT_VARS + wv + lv];
                    let w_eq = vm.eq_at_index(rho_bc_w, w_idx as usize);
                    let lw = if r_lane.len() == rho_bc_lane.len() {
                        vm.eq_shifted_range(r_lane, rho_bc_lane, a_start, l_base, a_cnt)
                    } else if r_lane.len() < rho_bc_lane.len() {
                        let mut ext = r_lane.to_vec();
                        ext.resize(rho_bc_lane.len(), vm.zero());
                        vm.eq_shifted_range(&ext, rho_bc_lane, a_start, l_base, a_cnt)
                    } else {
                        let mut ext = rho_bc_lane.to_vec();
                        ext.resize(r_lane.len(), vm.zero());
                        vm.eq_shifted_range(r_lane, &ext, a_start, l_base, a_cnt)
                    };
                    let bw = if let Some(&cached) = word_sb_cache.get(&op_p) {
                        cached
                    } else {
                        let v = vm.shift_bilinear(ShiftOp::unpack(op_p).unwrap(), r_word_j, rho_lo6);
                        word_sb_cache.insert(op_p, v);
                        v
                    };
                    let t1 = vm.mul(bc_sel, bw);
                    let t2 = vm.mul(w_eq, lw);
                    let t3 = vm.mul(t1, t2);
                    ca.push(e_sum);
                    cb.push(t3);
                }
                let cross_sum = vm.dot(&ca, &cb);
                w_terms.push(vm.mul(sc_g, cross_sum));
                #[cfg(test)]
                eprintln!("[VM-PROF]   word_reg[{m}] +b_cross: {}", vm.usage_summary());
            }
        }

        // (iii) 6 BinExt regions weights (grouped by `(slot, gf64_word, frob, lane_ref, active_start, active_count)`!).
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4g(ii) (word_regions): {}", vm.usage_summary());
        let mut beta_cache: HashMap<u16, SlotId> = HashMap::new();
        beta_cache.insert(0, beta_0_rho);
        let mut gf64_cache: HashMap<u16, SlotId> = HashMap::new();
        let tail_low6_dot = vm.eq_eval(&slots.uni_tail_bit[..6], rho_lo6);
        let eq_tau_k3 = vm.eq_table(&slots.uni_tail_bit[6..9]);
        let tail_high3_dot = vm.dot(&eq_tau_k3[5..8], &eq_uni_rho_k3[5..8]);
        let tail_low_high = vm.mul(tail_low6_dot, tail_high3_dot);
        let tail_bit_factor = vm.mul(gbe3, tail_low_high);

        for (m, reg) in spec.binext_regions.iter().enumerate() {
            let rv = reg.row_vars();
            let r_row = &uni_r_outer[..rv];
            let eq_ri = if rv == slots.eq_be_ri.vars {
                eq_be_ri.clone()
            } else {
                vm.eq_table(r_row)
            };
            let r_lane = &uni_r_outer[rv..rv + reg.lane_vars];
            let eq_rho_slot: &[SlotId] = if reg.slot_vars == 9 { &eq_kg_slot } else { &eq_uni_rho_slot3 };
            let seg_w = eval_binext_region_weight_vm(
                &mut vm,
                reg,
                r_row,
                &eq_ri,
                r_lane,
                &slots.uni_tail_slot[..reg.slot_vars],
                &slots.uni_tail_lane[..reg.lane_vars],
                tail_bit_factor,
                &uni_rho[..reg.segment_vars()],
                &eq_uni_rho_k3,
                eq_rho_slot,
                gbe,
                gbe2,
                &mut beta_cache,
                &mut gf64_cache,
            );
            let sel = seg_selector_eq(&mut vm, layout, reg.seg, &uni_rho);
            let sc_sel = vm.mul(sc_be[m], sel);
            w_terms.push(vm.mul(sc_sel, seg_w));
            #[cfg(test)]
            eprintln!("[VM-PROF]   be_reg[{m}] (rows={}): {}", reg.rows.len(), vm.usage_summary());
        }

        // (iv) `link_ranges`, `link_triples`, and `dynamic_positions` (block-32 factored for `count == 1`,
        //      and `base_hi` + 8-word limb factored for `count > 1`!).
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4g(iii) (binext_regions): {}", vm.usage_summary());
        let beta_gf64_0 = vm.tilde_beta_gf64_frob(0, rho_lo6);
        let eq_rho_lo3 = vm.eq_table(&rho_hi20[..3]);
        let eq_rho_lo5 = vm.eq_table(&rho_hi20[..5]);
        {
            let eq_lo = vm.eq_eval(&slots.uni_tau_b, rho_lo6);
            let eq_tl0 = vm.eq_at_index(&slots.uni_tau_l, 0);
            let mut single_word_acc: BTreeMap<usize, Vec<SlotId>> = BTreeMap::new();
            let mut multi_a: Vec<SlotId> = Vec::new();
            let mut multi_b: Vec<SlotId> = Vec::new();

            for (ri, r) in spec.link_ranges.iter().enumerate() {
                if r.count == 0 {
                    continue;
                }
                let er = eq_tr[ri];
                let s_start = layout.word_range(r.src_seg).start + r.src_word_base;
                let d_start = layout.word_range(r.dst_seg).start + r.dst_word_base;
                if r.count == 1 {
                    for (pi, &(sw, dw)) in r.word_pairs.iter().enumerate() {
                        let c = vm.mul(er, eq_tp[pi]);
                        single_word_acc.entry(s_start + sw).or_default().push(c);
                        single_word_acc.entry(d_start + dw).or_default().push(c);
                    }
                } else {
                    let s_offs: Vec<usize> = r.word_pairs.iter().map(|&(sw, _)| sw).collect();
                    let d_offs: Vec<usize> = r.word_pairs.iter().map(|&(_, dw)| dw).collect();
                    let s_side = eval_link_side_vm(
                        &mut vm,
                        &slots.uni_tau_l,
                        rho_hi20,
                        &eq_rho_lo3,
                        &eq_tp,
                        s_start,
                        r.src_stride_log,
                        r.count,
                        &s_offs,
                    );
                    let d_side = eval_link_side_vm(
                        &mut vm,
                        &slots.uni_tau_l,
                        rho_hi20,
                        &eq_rho_lo3,
                        &eq_tp,
                        d_start,
                        r.dst_stride_log,
                        r.count,
                        &d_offs,
                    );
                    multi_a.push(er);
                    multi_b.push(vm.xor(s_side, d_side));
                }
            }
            #[cfg(test)]
            eprintln!(
                "[VM-PROF]   links after ranges (single_words={} multi={}): {}",
                single_word_acc.len(),
                multi_a.len(),
                vm.usage_summary()
            );
            for (ti, r) in spec.link_triples.iter().enumerate() {
                if r.count == 0 {
                    continue;
                }
                let et = vm.mul(slots.uni_beta_t, eq_tr[ti]);
                let a_start = layout.word_range(r.a_seg).start + r.a_word_base;
                let b_start = layout.word_range(r.b_seg).start + r.b_word_base;
                let c_start = layout.word_range(r.c_seg).start + r.c_word_base;
                if r.count == 1 {
                    for (pi, &(aw, bw, cw)) in r.word_triples.iter().enumerate() {
                        let c = vm.mul(et, eq_tp[pi]);
                        single_word_acc.entry(a_start + aw).or_default().push(c);
                        single_word_acc.entry(b_start + bw).or_default().push(c);
                        single_word_acc.entry(c_start + cw).or_default().push(c);
                    }
                } else {
                    let a_offs: Vec<usize> = r.word_triples.iter().map(|&(aw, _, _)| aw).collect();
                    let b_offs: Vec<usize> = r.word_triples.iter().map(|&(_, bw, _)| bw).collect();
                    let c_offs: Vec<usize> = r.word_triples.iter().map(|&(_, _, cw)| cw).collect();
                    let a_side = eval_link_side_vm(
                        &mut vm,
                        &slots.uni_tau_l,
                        rho_hi20,
                        &eq_rho_lo3,
                        &eq_tp,
                        a_start,
                        r.a_stride_log,
                        r.count,
                        &a_offs,
                    );
                    let b_side = eval_link_side_vm(
                        &mut vm,
                        &slots.uni_tau_l,
                        rho_hi20,
                        &eq_rho_lo3,
                        &eq_tp,
                        b_start,
                        r.b_stride_log,
                        r.count,
                        &b_offs,
                    );
                    let c_side = eval_link_side_vm(
                        &mut vm,
                        &slots.uni_tau_l,
                        rho_hi20,
                        &eq_rho_lo3,
                        &eq_tp,
                        c_start,
                        r.c_stride_log,
                        r.count,
                        &c_offs,
                    );
                    multi_a.push(et);
                    multi_b.push(vm.sum_xor(&[a_side, b_side, c_side]));
                }
            }

            // Factor `single_word_acc` by `32`-word aligned blocks (`w >> 5`) so `eq_at_index(rho_hi20[5..], blk)` is ONCE per block!
            let mut by_blk: BTreeMap<usize, Vec<(usize, SlotId)>> = BTreeMap::new();
            for (w_pos, cs) in single_word_acc {
                let c = vm.sum_xor(&cs);
                if c != vm.zero() {
                    by_blk.entry(w_pos >> 5).or_default().push((w_pos & 31, c));
                }
            }
            let mut blk_a = Vec::with_capacity(by_blk.len());
            let mut blk_b = Vec::with_capacity(by_blk.len());
            for (blk, items) in by_blk {
                let hi_eq = vm.eq_at_index(&rho_hi20[5..], blk);
                let mut ia = Vec::with_capacity(items.len());
                let mut ib = Vec::with_capacity(items.len());
                for (lo, c) in items {
                    ia.push(c);
                    ib.push(eq_rho_lo5[lo]);
                }
                let lo_dot = vm.dot(&ia, &ib);
                blk_a.push(hi_eq);
                blk_b.push(lo_dot);
            }
            let single_sum = vm.dot(&blk_a, &blk_b);
            let multi_sum = vm.dot(&multi_a, &multi_b);
            let w_link = vm.fma(eq_tl0, single_sum, multi_sum);

            // `dynamic_positions` (`17` contiguous words in `SW_SELF_WORDS_LANE`!):
            let mut dyn_a = Vec::with_capacity(spec.dynamic_positions.len());
            let mut dyn_b = Vec::with_capacity(spec.dynamic_positions.len());
            let mut dyn_by_blk: BTreeMap<usize, Vec<(usize, SlotId)>> = BTreeMap::new();
            for (fi, &wp) in spec.dynamic_positions.iter().enumerate() {
                dyn_by_blk.entry(wp >> 5).or_default().push((wp & 31, eq_tr[fi]));
            }
            for (blk, items) in dyn_by_blk {
                let hi_eq = vm.eq_at_index(&rho_hi20[5..], blk);
                let mut ia = Vec::with_capacity(items.len());
                let mut ib = Vec::with_capacity(items.len());
                for (lo, c) in items {
                    ia.push(c);
                    ib.push(eq_rho_lo5[lo]);
                }
                dyn_a.push(hi_eq);
                dyn_b.push(vm.dot(&ia, &ib));
            }
            let w_dyn = vm.dot(&dyn_a, &dyn_b);
            let dyn_factor = vm.mul(slots.uni_beta_f, beta_gf64_0);
            let link_tot = vm.dot(&[eq_lo, dyn_factor], &[w_link, w_dyn]);
            w_terms.push(vm.mul(sc_link, link_tot));
        }

        // (v) `BinExtShoutSpec::eval_weight` (grouped by segment so `seg_selector_eq` is multiplied ONCE per segment!).
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4g(iv) (links): {}", vm.usage_summary());
        {
            let a_sel = seg_selector_eq(&mut vm, layout, bs_spec.arena_seg, &uni_rho);
            let eq_rk = vm.eq_eval(&bs_r_k, &uni_rho[SLOT_BIT_VARS..SLOT_BIT_VARS + bs_spec.log_k]);
            let w_arena_l = vm.mul(sc_bs_arena, a_sel);
            let w_arena_r = vm.mul(beta_0_rho, eq_rk);
            let w_arena = vm.mul(w_arena_l, w_arena_r);

            let mut by_seg: BTreeMap<usize, Vec<(SlotId, SlotId)>> = BTreeMap::new();
            for vr in &bs_spec.val_sources {
                if vr.count == 0 {
                    continue;
                }
                let rho_lane = &uni_rho[SLOT_BIT_VARS + vr.slot_vars..SLOT_BIT_VARS + vr.slot_vars + vr.lane_vars];
                let eq_s = if vr.slot_vars == 9 { eq_kg_slot[vr.slot_idx] } else { eq_uni_rho_slot3[vr.slot_idx] };
                let l_len = slots.bs_tau_i.len();
                let r_len = rho_lane.len();
                let lw = if l_len == r_len {
                    vm.eq_shifted_range(&slots.bs_tau_i, rho_lane, vr.q_start, vr.lane_start, vr.count)
                } else if l_len < r_len {
                    let mut ext = slots.bs_tau_i.clone();
                    ext.resize(r_len, vm.zero());
                    vm.eq_shifted_range(&ext, rho_lane, vr.q_start, vr.lane_start, vr.count)
                } else {
                    let mut ext = rho_lane.to_vec();
                    ext.resize(l_len, vm.zero());
                    vm.eq_shifted_range(&slots.bs_tau_i, &ext, vr.q_start, vr.lane_start, vr.count)
                };
                by_seg.entry(vr.seg.0).or_default().push((eq_s, lw));
            }
            let mut v_a = Vec::with_capacity(by_seg.len());
            let mut v_b = Vec::with_capacity(by_seg.len());
            for (seg_id, pairs) in by_seg {
                let sel = seg_selector_eq(&mut vm, layout, SegId(seg_id), &uni_rho);
                let (sa, sb): (Vec<SlotId>, Vec<SlotId>) = pairs.into_iter().unzip();
                v_a.push(sel);
                v_b.push(vm.dot(&sa, &sb));
            }
            let w_val_sum = vm.dot(&v_a, &v_b);
            let w_val_sc = vm.mul(sc_bs_val, beta_0_rho);
            let w_val = vm.mul(w_val_sc, w_val_sum);

            let i_sel = seg_selector_eq(&mut vm, layout, bs_spec.ind_seg, &uni_rho);
            let rho_row = &uni_rho[6..6 + bs_spec.log_n];
            let d = bs_spec.digits();
            let eq_zm = vm.eq_table(&bs_zp[..STEP_BSHOUT_DV]);
            let mut gp = sc_bs_ind;
            let mut pa = Vec::with_capacity(d);
            let mut pb = Vec::with_capacity(d);
            for m in 0..d {
                let eq_m = vm.eq_table(&bs_r_k[2 * m..2 * m + 2]);
                let col = vm.dot(&eq_m, &eq_uni_rho_lo6[4 * m..4 * m + 4]);
                pa.push(gp);
                pb.push(col);
                gp = vm.mul(gp, slots.bs_gamma_ind);
            }
            let prod_cols = vm.dot(&pa, &pb);
            let mut oa = Vec::with_capacity(6);
            let mut ob = Vec::with_capacity(6);
            for c_idx in 0..6usize {
                let cols_c: Vec<SlotId> = (0..d)
                    .map(|m| eq_uni_rho_lo6[bs_spec.oh_bit(c_idx, m)])
                    .collect();
                let col = vm.dot(&eq_zm[..d], &cols_c);
                oa.push(gp);
                ob.push(col);
                gp = vm.mul(gp, slots.bs_gamma_ind);
            }
            let oh_cols = vm.dot(&oa, &ob);
            let eq_ri = vm.eq_eval(&slots.bs_prod_r_i, rho_row);
            let eq_zi = vm.eq_eval(&bs_zp[STEP_BSHOUT_DV..], rho_row);
            let w_ind_dot = vm.dot(&[eq_ri, eq_zi], &[prod_cols, oh_cols]);
            let w_ind = vm.mul(i_sel, w_ind_dot);

            w_terms.push(vm.sum_xor(&[w_arena, w_val, w_ind]));
        }

        // (vi) `RingFrobGkrSpec::eval_weight`.
        {
            let seg = layout.segment(rf_spec.seg);
            let seg_sel = seg_selector_eq(&mut vm, layout, rf_spec.seg, &uni_rho);
            let rho_slot = &uni_rho[SLOT_BIT_VARS..SLOT_BIT_VARS + 3];
            let rho_lane = &uni_rho[SLOT_BIT_VARS + 3..seg.vars];
            let b_hi = rf_spec.base_lane >> 6;
            let eq_hi0 = vm.eq_at_index(&rho_lane[6..], b_hi);
            let eq_hi1 = vm.eq_at_index(&rho_lane[6..], b_hi + 1);
            let eq_hi2 = vm.eq_at_index(&rho_lane[6..], b_hi + 2);
            let eq_hi3 = vm.eq_at_index(&rho_lane[6..], b_hi + 3);

            let mut bp_vec = Vec::with_capacity(12);
            let mut bp = vm.one();
            for _ in 0..12 {
                bp_vec.push(bp);
                bp = vm.mul(bp, slots.rf_beta_rf);
            }
            let eq_r5_320 = vm.eq_range_sum(&rf_r5, 0, RF_FROB_COUNT);
            let g_rp = vm.geom_range_weight(slots.rf_beta_f, &rho_lane[..6], 0, RF_WORD_VARS);
            let mut s7_a = Vec::with_capacity(7);
            let mut s7_b = Vec::with_capacity(7);
            s7_a.push(bp_vec[0]);
            s7_b.push(vm.eq_at_index(&rho_lane[..6], RF_WORD_VARS + 7));
            for m in 0..5usize {
                s7_a.push(bp_vec[1 + m]);
                s7_b.push(vm.eq_at_index(&rho_lane[..6], RF_WORD_VARS + m));
            }
            s7_a.push(vm.mul(bp_vec[11], eq_r5_320));
            s7_b.push(g_rp);
            let slot7_acc = vm.dot(&s7_a, &s7_b);

            let eq_r0_lo = vm.eq_table(&rf_r0[..6]);
            let eq_rho_lo = vm.eq_table(&rho_lane[..6]);
            let mut s_res_acc = Vec::with_capacity(5);
            for m in 0..5usize {
                let mut ra = Vec::with_capacity(13);
                let mut rb = Vec::with_capacity(13);
                let mut a = m;
                while a < 64 {
                    ra.push(eq_r0_lo[a]);
                    rb.push(eq_rho_lo[a]);
                    a += 5;
                }
                s_res_acc.push(vm.dot(&ra, &rb));
            }
            let s_acc = vm.dot(&bp_vec[6..11], &s_res_acc);
            let acc_a_l = vm.mul(beta_0_rho, eq_hi3);
            let acc_a_r = vm.dot(&[eq_uni_rho_slot3[7], eq_uni_rho_slot3[4]], &[slot7_acc, s_acc]);
            let acc_a = vm.mul(acc_a_l, acc_a_r);

            let eq_r5_hi = vm.eq_table(&rf_r5[6..9]);
            let mut fb_a = Vec::with_capacity(5);
            let mut fb_b = Vec::with_capacity(5);
            for b in 0..5usize {
                let f_key = (64 * b) as u16;
                let bv = if let Some(&c) = beta_cache.get(&f_key) {
                    c
                } else {
                    let v = vm.tilde_beta_frob(f_key, &uni_rho[..SLOT_BIT_VARS]);
                    beta_cache.insert(f_key, v);
                    v
                };
                fb_a.push(eq_r5_hi[b]);
                fb_b.push(bv);
            }
            let frob_mix = vm.dot(&fb_a, &fb_b);
            let eq_r5_lo_dot = vm.eq_eval(&rf_r5[..6], &rho_lane[..6]);
            let bf8 = vm.pow_ext(slots.rf_beta_f, 8);
            let bf16 = vm.square(bf8);
            let g_slot_8 = vm.geom_range_weight(slots.rf_beta_f, rho_slot, 0, 8);
            let g_slot_rem = vm.geom_range_weight(slots.rf_beta_f, rho_slot, 0, RF_WORD_VARS - 16);
            let bf8_hi1 = vm.mul(bf8, eq_hi1);
            let bf16_hi2 = vm.mul(bf16, eq_hi2);
            let z_slot_lane = vm.dot(&[eq_hi0, bf8_hi1, bf16_hi2], &[g_slot_8, g_slot_8, g_slot_rem]);
            let acc_b_l = vm.mul(bp_vec[11], frob_mix);
            let acc_b_r = vm.mul(eq_r5_lo_dot, z_slot_lane);
            let acc_b = vm.mul(acc_b_l, acc_b_r);
            let w_rf_l = vm.mul(sc_rf, seg_sel);
            let w_rf_r = vm.xor(acc_a, acc_b);
            let w_rf = vm.mul(w_rf_l, w_rf_r);
            w_terms.push(w_rf);
        }

        // (vii) `Radix4FftGkrSpec::eval_weight`.
        {
            let d_final = fg_spec.d_final();
            let cw_sel = seg_selector_eq(&mut vm, layout, fg_spec.cw_seg, &uni_rho);
            let mut rho_cw_bit = Vec::with_capacity(9);
            rho_cw_bit.extend_from_slice(&uni_rho[..6]);
            rho_cw_bit.extend_from_slice(&uni_rho[6 + d_final..6 + d_final + 3]);
            let beta_cw = vm.tilde_beta_frob(0, &rho_cw_bit);
            let eq_r0_pos = vm.eq_eval(&slots.r4fft_r0, &uni_rho[6..6 + d_final]);
            let w_cw_l = vm.mul(sc_fft_cw, cw_sel);
            let w_cw_r = vm.mul(eq_r0_pos, beta_cw);
            let w_cw = vm.mul(w_cw_l, w_cw_r);

            let c_seg = layout.segment(fg_spec.coeffs_seg);
            let coeff_vars = SLOT_BIT_VARS + fg_spec.final_vars;
            let c_sel_seg = seg_selector_eq(&mut vm, layout, fg_spec.coeffs_seg, &uni_rho);
            let c_sel_sub = vm.eq_at_index(&uni_rho[coeff_vars..c_seg.vars], fg_spec.coeffs_sub);
            let c_sel = vm.mul(c_sel_seg, c_sel_sub);
            let eq_rc = vm.eq_eval(&r4fft_r_coeffs, &uni_rho[SLOT_BIT_VARS..coeff_vars]);
            let w_coeffs_l = vm.mul(sc_fft_coeffs, c_sel);
            let w_coeffs_r = vm.mul(beta_0_rho, eq_rc);
            let w_coeffs = vm.mul(w_coeffs_l, w_coeffs_r);
            w_terms.push(vm.xor(w_cw, w_coeffs));
        }

        // (viii) Word-duplex `TranscriptCheckSpec::eval_weight` + (ix) `SqueezeCheckSpec::eval_weight`.
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4g(v..vii) (bshout+rf+fft): {}", vm.usage_summary());
        {
            let k_sel_eq = seg_selector_eq(&mut vm, layout, ts_spec.keccak_seg, &uni_rho);
            let rho_kw = &uni_rho[6..11];
            let rho_kl = &uni_rho[11..11 + STEP_KECCAK_LOG_INSTANCES];
            let rho_kh = uni_rho[11 + STEP_KECCAK_LOG_INSTANCES];

            let eq_kw = vm.eq_table(rho_kw);
            let g_blk = vm.geom_range_weight(zeta, &rho_kw[..4], 0, BLOCK_WORDS);
            let block_w_sum = vm.mul_one_xor(g_blk, rho_kw[4]);
            let rate_w_sum = vm.fma(eta, eq_kw[BLOCK_WORDS], block_w_sum);

            let (out_sel, in_sel) = vm.mul_split(k_sel_eq, rho_kh);

            // 1. Duplex `M[p][0..17] = Input[p][0..17] ^ Output[p-1][0..17]`.
            let g_in = vm.geom_range_weight(z16, rho_kl, 0, ts_spec.t_calls);
            let g_out = if ts_spec.t_calls > 1 {
                let g = vm.geom_range_weight(z16, rho_kl, 0, ts_spec.t_calls - 1);
                vm.mul(z16, g)
            } else {
                vm.zero()
            };
            let mut tr_word_terms = Vec::with_capacity(16);
            let abs_r = vm.dot(&[in_sel, out_sel], &[g_in, g_out]);
            tr_word_terms.push(vm.mul(rate_w_sum, abs_r));

            // 2. Witness spans (factor `limb5_factor` ONCE across all aligned `BinExtSlots` spans!).
            let z2 = vm.pow_ext(zeta, 2);
            let z3 = vm.pow_ext(zeta, 3);
            let z4 = vm.pow_ext(zeta, 4);
            let tr_limb5_factor = vm.dot(&[vm.one(), zeta, z2, z3, z4], &eq_rho_lo3[..5]);

            let mut span_single_by_blk: BTreeMap<usize, Vec<(usize, SlotId)>> = BTreeMap::new();
            let mut span_raw_a: Vec<SlotId> = Vec::new();
            let mut span_raw_b: Vec<SlotId> = Vec::new();
            let mut span_ext_a: Vec<SlotId> = Vec::new();
            let mut span_ext_b: Vec<SlotId> = Vec::new();
            let mut span_ext_sum_terms: Vec<SlotId> = Vec::new();
            for sp in &ts_spec.witness_spans {
                if sp.count == 0 {
                    continue;
                }
                let base_g0 = layout.word_range(sp.seg).start + sp.base_word;
                let z_off0 = vm.pow_ext(zeta, sp.stream_word_offset as u64);
                let z_step = if sp.count > 1 { vm.pow_ext(zeta, sp.stream_word_stride as u64) } else { vm.one() };
                let sl = if sp.count > 1 {
                    debug_assert!(sp.stride_words.is_power_of_two());
                    sp.stride_words.trailing_zeros() as usize
                } else {
                    0
                };
                let low_mask = (1usize << sl) - 1;

                match sp.elem_kind {
                    WitnessElemKind::RawWords { num_words } => {
                        if sp.count == 1 {
                            if num_words == 1 {
                                span_single_by_blk.entry(base_g0 >> 5).or_default().push((base_g0 & 31, z_off0));
                            } else {
                                span_raw_a.push(z_off0);
                                span_raw_b.push(vm.geom_range_weight(zeta, rho_hi20, base_g0, num_words));
                            }
                        } else {
                            let mut zw = z_off0;
                            for w_off in 0..num_words {
                                let bg = base_g0 + w_off;
                                let low_eq = vm.eq_at_index(&rho_hi20[..sl], bg & low_mask);
                                let hi_g = vm.geom_range_weight(z_step, &rho_hi20[sl..], bg >> sl, sp.count);
                                span_raw_a.push(zw);
                                span_raw_b.push(vm.mul(low_eq, hi_g));
                                if w_off + 1 < num_words {
                                    zw = vm.mul(zw, zeta);
                                }
                            }
                        }
                    }
                    WitnessElemKind::BinExtSlots { num_exts } => {
                        if (base_g0 & 7) == 0 && sp.count == 1 {
                            let g_slots = if num_exts == 1 {
                                vm.eq_at_index(&rho_hi20[3..], base_g0 >> 3)
                            } else {
                                vm.geom_range_weight(z5, &rho_hi20[3..], base_g0 >> 3, num_exts)
                            };
                            span_ext_a.push(z_off0);
                            span_ext_b.push(g_slots);
                        } else if (base_g0 & 7) == 0 && sp.count > 1 && sl >= 3 {
                            let mut za = Vec::with_capacity(num_exts);
                            let mut zb = Vec::with_capacity(num_exts);
                            let mut ze = z_off0;
                            for e in 0..num_exts {
                                let slot_g = (base_g0 >> 3) + e;
                                let sl_slot = sl - 3;
                                let low_s = vm.eq_at_index(&rho_hi20[3..3 + sl_slot], slot_g & ((1usize << sl_slot) - 1));
                                let hi_s = vm.geom_range_weight(z_step, &rho_hi20[sl..], slot_g >> sl_slot, sp.count);
                                za.push(ze);
                                zb.push(vm.mul(low_s, hi_s));
                                if e + 1 < num_exts {
                                    ze = vm.mul(ze, z5);
                                }
                            }
                            span_ext_sum_terms.push(vm.dot(&za, &zb));
                        } else {
                            let mut zw = z_off0;
                            for e in 0..num_exts {
                                for limb in 0..5usize {
                                    let bg = base_g0 + e * 8 + limb;
                                    if sp.count == 1 {
                                        span_single_by_blk.entry(bg >> 5).or_default().push((bg & 31, zw));
                                    } else {
                                        let low_eq = vm.eq_at_index(&rho_hi20[..sl], bg & low_mask);
                                        let hi_g = vm.geom_range_weight(z_step, &rho_hi20[sl..], bg >> sl, sp.count);
                                        span_raw_a.push(zw);
                                        span_raw_b.push(vm.mul(low_eq, hi_g));
                                    }
                                    zw = vm.mul(zw, zeta);
                                }
                            }
                        }
                    }
                }
            }
            if !span_ext_a.is_empty() {
                span_ext_sum_terms.push(vm.dot(&span_ext_a, &span_ext_b));
            }
            if !span_ext_sum_terms.is_empty() {
                let ext_tot = vm.sum_xor(&span_ext_sum_terms);
                tr_word_terms.push(vm.mul(tr_limb5_factor, ext_tot));
            }
            if !span_single_by_blk.is_empty() {
                let mut ba = Vec::with_capacity(span_single_by_blk.len());
                let mut bb = Vec::with_capacity(span_single_by_blk.len());
                for (blk, items) in span_single_by_blk {
                    let hi_eq = vm.eq_at_index(&rho_hi20[5..], blk);
                    let mut by_lo: BTreeMap<usize, Vec<SlotId>> = BTreeMap::new();
                    for (lo, c) in items {
                        by_lo.entry(lo).or_default().push(c);
                    }
                    let mut ia = Vec::with_capacity(by_lo.len());
                    let mut ib = Vec::with_capacity(by_lo.len());
                    for (lo, cs) in by_lo {
                        ia.push(vm.sum_xor(&cs));
                        ib.push(eq_rho_lo5[lo]);
                    }
                    ba.push(hi_eq);
                    bb.push(vm.dot(&ia, &ib));
                }
                tr_word_terms.push(vm.dot(&ba, &bb));
            }
            if !span_raw_a.is_empty() {
                tr_word_terms.push(vm.dot(&span_raw_a, &span_raw_b));
            }
            #[cfg(test)]
            eprintln!("[VM-PROF]   tr after wit_spans: {}", vm.usage_summary());

            // 3. Optional `P_PROG`-pinned `ConstWordsTable`.
            if let Some(ct) = &ts_spec.const_words_table {
                let c_start = layout.word_range(ct.seg).start + ct.base_word;
                let bb = ct.block_bits;
                let hi_blk = vm.eq_at_index(&rho_hi20[bb..], c_start >> bb);
                let mut ct_a = Vec::with_capacity(ct.entries.len());
                let mut ct_b = Vec::with_capacity(ct.entries.len());
                #[cfg(test)]
                let ct_occ_total: usize = ct.entries.iter().map(|e| e.occurrences.len()).sum();
                for e in &ct.entries {
                    let mut occ_terms = Vec::with_capacity(e.occurrences.len());
                    for &(off, st, cnt) in &e.occurrences {
                        let z_off = vm.pow_ext(zeta, off as u64);
                        let term = if cnt == 1 {
                            z_off
                        } else {
                            let z_st = vm.pow_ext(zeta, st as u64);
                            let gs = vm.geom_sum(z_st, cnt);
                            vm.mul(z_off, gs)
                        };
                        occ_terms.push(term);
                    }
                    let z_occ = vm.sum_xor(&occ_terms);
                    let g = if e.word_len == 1 {
                        vm.eq_at_index(&rho_hi20[..bb], e.word_offset)
                    } else {
                        vm.geom_range_weight(zeta, &rho_hi20[..bb], e.word_offset, e.word_len)
                    };
                    ct_a.push(z_occ);
                    ct_b.push(g);
                }
                let ct_acc = vm.dot(&ct_a, &ct_b);
                tr_word_terms.push(vm.mul(hi_blk, ct_acc));
                #[cfg(test)]
                eprintln!("[VM-PROF]   tr after const_words (entries={} occs={}): {}", ct.entries.len(), ct_occ_total, vm.usage_summary());
            }

            let tr_word_sum = vm.sum_xor(&tr_word_terms);
            let tr_sc = vm.mul(sc_tr, beta_gf64_0);
            w_terms.push(vm.mul(tr_sc, tr_word_sum));

            // (ix) Optional `SqueezeCheckSpec::eval_weight`.
            if let (Some(sq_spec), Some(sc_sq_val)) = (&spec.squeeze, sc_sq) {
                let z_sq = slots.uni_sqz_zeta;
                let mut z_sq_pows = Vec::with_capacity(RATE_WORDS);
                let mut zp_s = vm.one();
                for _ in 0..RATE_WORDS {
                    z_sq_pows.push(zp_s);
                    zp_s = vm.mul(zp_s, z_sq);
                }
                let mut prefix_kw = [vm.zero(); RATE_WORDS + 1];
                for w in 0..RATE_WORDS {
                    let prod = vm.mul(z_sq_pows[w], eq_kw[w]);
                    prefix_kw[w + 1] = vm.xor(prefix_kw[w], prod);
                }

                // Group `call_runs` by `used_words` so `prefix_kw[u]` is multiplied ONCE per distinct `u`!
                let mut by_uw: BTreeMap<usize, Vec<(SlotId, SlotId)>> = BTreeMap::new();
                for r in &sq_spec.call_runs {
                    let z_off = vm.pow_ext(z_sq, r.sqz_word_offset as u64);
                    let g = if r.count == 1 {
                        vm.eq_at_index(rho_kl, r.p_start)
                    } else {
                        let z_u = vm.pow_ext(z_sq, r.used_words as u64);
                        let sl = r.p_stride.trailing_zeros() as usize;
                        if sl == 0 {
                            vm.geom_range_weight(z_u, rho_kl, r.p_start, r.count)
                        } else {
                            let low_mask = (1usize << sl) - 1;
                            let low_e = vm.eq_at_index(&rho_kl[..sl], r.p_start & low_mask);
                            let hi_g = vm.geom_range_weight(z_u, &rho_kl[sl..], r.p_start >> sl, r.count);
                            vm.mul(low_e, hi_g)
                        }
                    };
                    by_uw.entry(r.used_words).or_default().push((z_off, g));
                }
                let mut lhs_a = Vec::with_capacity(by_uw.len());
                let mut lhs_b = Vec::with_capacity(by_uw.len());
                for (uw, pairs) in by_uw {
                    let (ra, rb): (Vec<SlotId>, Vec<SlotId>) = pairs.into_iter().unzip();
                    lhs_a.push(prefix_kw[uw]);
                    lhs_b.push(vm.dot(&ra, &rb));
                }
                let sq_lhs = vm.dot(&lhs_a, &lhs_b);

                // RHS destination spans (factor `limb5_factor` ONCE across all aligned 5-limb `BinExt` spans!).
                let limb5_factor = vm.dot(&z_sq_pows[..5], &eq_rho_lo3[..5]);
                let mut ext_a = Vec::with_capacity(sq_spec.dst_spans.len());
                let mut ext_b = Vec::with_capacity(sq_spec.dst_spans.len());
                let mut raw_a = Vec::new();
                let mut raw_b = Vec::new();
                for sp in &sq_spec.dst_spans {
                    if sp.count == 0 {
                        continue;
                    }
                    let d_start = layout.word_range(sp.seg).start + sp.base_word;
                    let z_off = vm.pow_ext(z_sq, sp.sqz_word_offset as u64);
                    let z_step = if sp.count > 1 { vm.pow_ext(z_sq, sp.sqz_word_stride as u64) } else { vm.one() };
                    let sl_s = if sp.count > 1 { sp.stride_words.trailing_zeros() as usize } else { 0 };
                    if sp.elem_words == 5 && (d_start & 7) == 0 && (sp.count == 1 || sl_s >= 3) {
                        let w_g = if sp.count == 1 {
                            vm.eq_at_index(&rho_hi20[3..], d_start >> 3)
                        } else {
                            let sl_slot = sl_s - 3;
                            let low_s = vm.eq_at_index(&rho_hi20[3..3 + sl_slot], (d_start >> 3) & ((1usize << sl_slot) - 1));
                            let hi_g = vm.geom_range_weight(z_step, &rho_hi20[sl_s..], d_start >> sl_s, sp.count);
                            vm.mul(low_s, hi_g)
                        };
                        ext_a.push(z_off);
                        ext_b.push(w_g);
                    } else {
                        let low_mask = (1usize << sl_s) - 1;
                        let mut zw = z_off;
                        for limb in 0..sp.elem_words {
                            let bg = d_start + limb;
                            let w_g = if sp.count == 1 {
                                vm.eq_at_index(rho_hi20, bg)
                            } else {
                                let low_e = vm.eq_at_index(&rho_hi20[..sl_s], bg & low_mask);
                                let hi_g = vm.geom_range_weight(z_step, &rho_hi20[sl_s..], bg >> sl_s, sp.count);
                                vm.mul(low_e, hi_g)
                            };
                            raw_a.push(zw);
                            raw_b.push(w_g);
                            if limb + 1 < sp.elem_words {
                                zw = vm.mul(zw, z_sq);
                            }
                        }
                    }
                }
                let ext_sum = vm.dot(&ext_a, &ext_b);
                let raw_sum = vm.dot(&raw_a, &raw_b);
                let sq_rhs = vm.fma(limb5_factor, ext_sum, raw_sum);
                let sq_inner = vm.fma(out_sel, sq_lhs, sq_rhs);
                let sq_scale = vm.mul(sc_sq_val, beta_gf64_0);
                w_terms.push(vm.mul(sq_scale, sq_inner));
            }
        }

        let w_total = vm.sum_xor(&w_terms);
        if !parent {
            return vm.try_finish().map(|program| (program, uni_target, w_total));
        }
        let exp_inner = vm.mul(w_total, slots.uni_table_val);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.uni_inner, STEP_BIT_VARS), exp_inner);
        #[cfg(test)]
        eprintln!("[VM-PROF] after 4g(ix) (transcript): {}", vm.usage_summary());
        w_total
    };

    // --------------------------------------------------------------------------------------------
    // 5. Parent `BinPcs::verify` (`RingSwitch`, `RingSumcheck`, `RingFrob` alpha->t_tab/f_alpha, `BaseFold`)
    // --------------------------------------------------------------------------------------------
    {
        // 5a. Ring-Switch: `<lane_evals[0..64], eq(uni_rho[0..6])> == uni_table_val`.
        let lane_slots: Vec<SlotId> = (0..64usize)
            .map(|i| SumcheckMap::slot_of(slots.lane_evals_lane_start + (i >> 3), i & 7))
            .collect();
        let rs_dot = vm.dot(&lane_slots, &eq_uni_rho_lo6);
        vm.assert_eq_if_nz(rs_dot, slots.uni_table_val);

        // 5b. `RingFrob` alpha-derived inputs (`f_alpha` and `t_tab[0..5]`).
        let alpha = slots.pcs_alpha;
        let a2 = vm.square(alpha);
        let a3 = vm.mul(a2, alpha);
        let a4 = vm.square(a2);
        let mut a64 = a4;
        for _ in 0..4 {
            a64 = vm.square(a64);
        }
        let exp_f_alpha = vm.sum_xor(&[a64, a4, a3, alpha, vm.one()]);
        vm.assert_eq_if_nz(slots.pcs_rf_f_alpha_mirror, exp_f_alpha);

        let a128 = vm.square(a64);
        let a192 = vm.mul(a128, a64);
        let a256 = vm.square(a128);
        let a64_pows = [vm.one(), a64, a128, a192, a256];
        let tab_y = dual_y_frob_tables();
        for b in 0..5usize {
            let mut ta = Vec::new();
            let mut tb = Vec::new();
            for v in 0..5usize {
                if tab_y[b][v] != 0 {
                    let mut m = tab_y[b][v];
                    let mut g = BinExt::ZERO;
                    while m != 0 {
                        let bit = m.trailing_zeros() as usize;
                        let mut p = BinExt::ONE;
                        for _ in 0..bit {
                            p = p.mul_y();
                        }
                        g ^= p;
                        m &= m - 1;
                    }
                    ta.push(a64_pows[v]);
                    tb.push(vm.const_ext(g));
                }
            }
            let exp_tb = vm.dot(&ta, &tb);
            vm.assert_eq_if_nz(slots.pcs_rf_t_tab_mirror[b], exp_tb);
        }

        // 5c. The opening's sum-check: `init == sigma`, `final == P_low~(r_tail) * w_eval(r')`,
        //     `r' = (alpha_0..alpha_9, r_tail)`. A fold round's chain `slot 1` is the sent `c0` plus
        //     the `beta` term, `c0 + beta (e0 + alpha e1)`, so the chain's claim update is the
        //     affine round's `c0 + alpha (c1 + alpha c2) + beta (e0 + alpha e1)`. Its `alpha`s and
        //     `beta`s fold the code (linked to the fold gadgets).
        vm.assert_eq_if_nz(SumcheckMap::deg2_init(sc.pcs_ring_sc), slots.pcs_sigma_mirror);
        for k in 0..STEP_TOTAL_FOLDS {
            let alpha_k = SumcheckMap::slot_of(sc.pcs_ring_sc + k, 3);
            let e = vm.fma(alpha_k, slots.pcs_fold_terms[2 * k + 1], slots.pcs_fold_terms[2 * k]);
            let c0_shifted = vm.fma(slots.pcs_fold_beta[k], e, slots.pcs_fold_c0[k]);
            vm.assert_eq_if_nz(SumcheckMap::slot_of(sc.pcs_ring_sc + k, 1), c0_shifted);
        }
        let ring_rhs = vm.mul(slots.pcs_final_mle_mirror, slots.pcs_w_eval_mirror);
        vm.assert_eq_if_nz(SumcheckMap::deg2_final(sc.pcs_ring_sc, STEP_WORD_VARS), ring_rhs);
        #[cfg(test)]
        eprintln!("[VM-PROF] after 5 (pcs FINAL): {}", vm.usage_summary());
    }

    vm.try_finish().map(|program| (program, uni_target, w_total))
}

/// Evaluate `StructuredWordCo::eval_region_weight` inside `EvalVm`, factored hierarchically by
/// `(lane_ref, active_start, active_count)` -> `side in 0..3` -> `op` -> `word_idx` (only 2 `gw`
/// muls per `(lane_ref, start, cnt)` instead of per `(w_idx, op)`!).
#[allow(clippy::too_many_arguments)]
fn eval_word_region_weight_vm(
    vm: &mut EvalVmBuilder,
    reg: &StructWordRegion,
    r_j: &[SlotId],
    eq_word_ri: &[SlotId],
    r_lane: &[SlotId],
    rho_seg: &[SlotId],
    gw: SlotId,
    gw2: SlotId,
    sb_cache: &mut HashMap<u32, SlotId>,
) -> SlotId {
    let rho_j = &rho_seg[..BIT_VARS];
    let rho_w = &rho_seg[BIT_VARS..BIT_VARS + reg.word_vars];
    let rho_lane = &rho_seg[BIT_VARS + reg.word_vars..];
    let eq_rho_w = vm.eq_table(rho_w);

    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    struct LaneKey {
        lr: LaneRef,
        start: usize,
        cnt: usize,
    }
    type OpMap = BTreeMap<u32, BTreeMap<u32, Vec<SlotId>>>;
    let mut by_lane: BTreeMap<LaneKey, [OpMap; 3]> = BTreeMap::new();
    for (i, row) in reg.rows.iter().enumerate() {
        if row.active_count == 0 {
            continue;
        }
        let ei = eq_word_ri[i];
        for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
            for &t in &lin.terms {
                let lk = LaneKey { lr: t.lane_ref, start: row.active_start, cnt: row.active_count };
                by_lane
                    .entry(lk)
                    .or_insert_with(|| [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()])[side]
                    .entry(t.op.pack())
                    .or_default()
                    .entry(t.word_idx)
                    .or_default()
                    .push(ei);
            }
        }
    }

    let mut lane_a = Vec::with_capacity(by_lane.len());
    let mut lane_b = Vec::with_capacity(by_lane.len());
    for (lk, side_maps) in by_lane {
        let mut s_vals = [vm.zero(); 3];
        for (side, by_op) in side_maps.into_iter().enumerate() {
            let mut op_a = Vec::with_capacity(by_op.len());
            let mut op_b = Vec::with_capacity(by_op.len());
            for (op_p, by_w) in by_op {
                let mut w_a = Vec::with_capacity(by_w.len());
                let mut w_b = Vec::with_capacity(by_w.len());
                for (w_idx, eis) in by_w {
                    let s = vm.sum_xor(&eis);
                    if s != vm.zero() {
                        w_a.push(s);
                        w_b.push(eq_rho_w[w_idx as usize]);
                    }
                }
                let w_sum = vm.dot(&w_a, &w_b);
                if w_sum != vm.zero() {
                    let sb = if let Some(&cached) = sb_cache.get(&op_p) {
                        cached
                    } else {
                        let v = vm.shift_bilinear(ShiftOp::unpack(op_p).unwrap(), r_j, rho_j);
                        sb_cache.insert(op_p, v);
                        v
                    };
                    op_a.push(sb);
                    op_b.push(w_sum);
                }
            }
            s_vals[side] = vm.dot(&op_a, &op_b);
        }
        let combined = vm.dot(&[vm.one(), gw, gw2], &s_vals);
        if combined != vm.zero() {
            let lw = vm.lane_ref_weight(lk.lr, r_lane, rho_lane, lk.start, lk.cnt);
            lane_a.push(lw);
            lane_b.push(combined);
        }
    }
    vm.dot(&lane_a, &lane_b)
}

/// Evaluate `sum_{pi} eq_tp[pi] * eval_strided_word_sum(tau_l, rho_hi, start + w_offs[pi], sl, count)`
/// for a multi-lane (`count > 1`) link side, factoring shared `base_hi = (start + w_off) >> sl`
/// and (when `sl >= 3`) shared 8-word limb dots across `eq_rho_lo3`!
#[allow(clippy::too_many_arguments)]
fn eval_link_side_vm(
    vm: &mut EvalVmBuilder,
    tau_l: &[SlotId],
    rho_hi: &[SlotId],
    eq_rho_lo3: &[SlotId],
    eq_tp: &[SlotId],
    start: usize,
    sl: usize,
    count: usize,
    w_offs: &[usize],
) -> SlotId {
    let low_mask = (1usize << sl) - 1;
    let hi_rho = &rho_hi[sl..];
    let l_len = tau_l.len();
    let h_len = hi_rho.len();

    let mut by_bhi: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
    for (pi, &wo) in w_offs.iter().enumerate() {
        let w = start + wo;
        by_bhi.entry(w >> sl).or_default().push((pi, w & low_mask));
    }

    let mut bhi_a = Vec::with_capacity(by_bhi.len());
    let mut bhi_b = Vec::with_capacity(by_bhi.len());
    for (base_hi, items) in by_bhi {
        let high_sum = if l_len == h_len {
            vm.eq_shifted_range(tau_l, hi_rho, 0, base_hi, count)
        } else if l_len < h_len {
            let mut ext = tau_l.to_vec();
            ext.resize(h_len, vm.zero());
            vm.eq_shifted_range(&ext, hi_rho, 0, base_hi, count)
        } else {
            let mut ext = hi_rho.to_vec();
            ext.resize(l_len, vm.zero());
            vm.eq_shifted_range(tau_l, &ext, 0, base_hi, count)
        };
        let low_sum = if sl == 0 {
            let ps: Vec<SlotId> = items.iter().map(|&(pi, _)| eq_tp[pi]).collect();
            vm.sum_xor(&ps)
        } else if sl >= 3 {
            let mut by_slot: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
            for (pi, low) in items {
                by_slot.entry(low >> 3).or_default().push((pi, low & 7));
            }
            let mut sa = Vec::with_capacity(by_slot.len());
            let mut sb = Vec::with_capacity(by_slot.len());
            for (slot_g, limbs) in by_slot {
                let mut la = Vec::with_capacity(limbs.len());
                let mut lb = Vec::with_capacity(limbs.len());
                for (pi, limb) in limbs {
                    la.push(eq_tp[pi]);
                    lb.push(eq_rho_lo3[limb]);
                }
                let limb_dot = vm.dot(&la, &lb);
                let slot_eq = vm.eq_at_index(&rho_hi[3..sl], slot_g);
                sa.push(slot_eq);
                sb.push(limb_dot);
            }
            vm.dot(&sa, &sb)
        } else {
            let mut la = Vec::with_capacity(items.len());
            let mut lb = Vec::with_capacity(items.len());
            for (pi, low) in items {
                la.push(eq_tp[pi]);
                lb.push(vm.eq_at_index(&rho_hi[..sl], low));
            }
            vm.dot(&la, &lb)
        };
        bhi_a.push(high_sum);
        bhi_b.push(low_sum);
    }
    vm.dot(&bhi_a, &bhi_b)
}

/// Evaluate `RowSimdBinExtCo::eval_region_weight` inside `EvalVm`, factored hierarchically by
/// `(lane_ref, active_start, active_count)` -> `side in 0..3` -> `(gf64_word, frob)` -> `slot`,
/// with SSA diagonal compression (`slot == row` -> single `eq_shifted_range`) and partial `tail_lane_range`!
#[allow(clippy::too_many_arguments)]
fn eval_binext_region_weight_vm(
    vm: &mut EvalVmBuilder,
    reg: &RowBinExtRegion,
    r_row: &[SlotId],
    eq_be_ri: &[SlotId],
    r_lane: &[SlotId],
    tau_tail_slot: &[SlotId],
    tau_tail_lane: &[SlotId],
    tail_bit_factor: SlotId,
    rho_seg: &[SlotId],
    eq_rho_k3: &[SlotId],
    eq_rho_slot: &[SlotId],
    gbe: SlotId,
    gbe2: SlotId,
    beta_cache: &mut HashMap<u16, SlotId>,
    gf64_cache: &mut HashMap<u16, SlotId>,
) -> SlotId {
    let rho_bit = &rho_seg[..SLOT_BIT_VARS];
    let rho_slot = &rho_seg[SLOT_BIT_VARS..SLOT_BIT_VARS + reg.slot_vars];
    let rho_lane = &rho_seg[SLOT_BIT_VARS + reg.slot_vars..];

    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    struct LaneKey {
        lr: LaneRef,
        start: usize,
        cnt: usize,
    }
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    struct BitKey {
        gf64_w: Option<u8>,
        frob: u16,
    }
    type BitMap = BTreeMap<BitKey, BTreeMap<u32, Vec<usize>>>;
    let mut by_lane: BTreeMap<LaneKey, [BitMap; 3]> = BTreeMap::new();
    for (i, row) in reg.rows.iter().enumerate() {
        if row.active_count == 0 {
            continue;
        }
        for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
            for &t in &lin.terms {
                let lk = LaneKey { lr: t.lane_ref, start: row.active_start, cnt: row.active_count };
                let bk = BitKey { gf64_w: t.gf64_word, frob: t.frob };
                by_lane
                    .entry(lk)
                    .or_insert_with(|| [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()])[side]
                    .entry(bk)
                    .or_default()
                    .entry(t.slot)
                    .or_default()
                    .push(i);
            }
        }
    }

    let mut lane_a = Vec::with_capacity(by_lane.len());
    let mut lane_b = Vec::with_capacity(by_lane.len());
    for (lk, side_maps) in by_lane {
        let mut s_vals = [vm.zero(); 3];
        for (side, by_bit) in side_maps.into_iter().enumerate() {
            let mut bit_a = Vec::with_capacity(by_bit.len());
            let mut bit_b = Vec::with_capacity(by_bit.len());
            for (bk, by_slot) in by_bit {
                // SSA diagonal compression: collapse contiguous `(slot == k, rows == [k])` prefix into ONE `eq_shifted_range`!
                let mut diag_len = 0usize;
                if reg.slot_vars == 9 && r_row.len() == reg.slot_vars {
                    while let Some(rows) = by_slot.get(&(diag_len as u32)) {
                        if rows.len() == 1 && rows[0] == diag_len {
                            diag_len += 1;
                        } else {
                            break;
                        }
                    }
                }
                let diag_sum = if diag_len >= 4 {
                    vm.eq_shifted_range(r_row, rho_slot, 0, 0, diag_len)
                } else {
                    diag_len = 0;
                    vm.zero()
                };

                let mut s_a = Vec::with_capacity(by_slot.len().saturating_sub(diag_len));
                let mut s_b = Vec::with_capacity(by_slot.len().saturating_sub(diag_len));
                for (slot, row_idxs) in by_slot {
                    if (slot as usize) < diag_len {
                        continue;
                    }
                    let eis: Vec<SlotId> = row_idxs.iter().map(|&idx| eq_be_ri[idx]).collect();
                    let s = vm.sum_xor(&eis);
                    if s != vm.zero() {
                        s_a.push(s);
                        s_b.push(eq_rho_slot[slot as usize]);
                    }
                }
                let rest_sum = vm.dot(&s_a, &s_b);
                let s_sum = vm.xor(diag_sum, rest_sum);
                if s_sum != vm.zero() {
                    let bw = match bk.gf64_w {
                        None => {
                            if let Some(&cached) = beta_cache.get(&bk.frob) {
                                cached
                            } else {
                                let v = vm.tilde_beta_frob(bk.frob, rho_bit);
                                beta_cache.insert(bk.frob, v);
                                v
                            }
                        }
                        Some(w) => {
                            let f = bk.frob % 64;
                            let gf_b = if let Some(&cached) = gf64_cache.get(&f) {
                                cached
                            } else {
                                let v = vm.tilde_beta_gf64_frob(f, &rho_bit[..BIT_VARS]);
                                gf64_cache.insert(f, v);
                                v
                            };
                            vm.mul(eq_rho_k3[w as usize], gf_b)
                        }
                    };
                    bit_a.push(bw);
                    bit_b.push(s_sum);
                }
            }
            s_vals[side] = vm.dot(&bit_a, &bit_b);
        }
        let combined = vm.dot(&[vm.one(), gbe, gbe2], &s_vals);
        if combined != vm.zero() {
            let lw = vm.lane_ref_weight(lk.lr, r_lane, rho_lane, lk.start, lk.cnt);
            lane_a.push(lw);
            lane_b.push(combined);
        }
    }
    let alg_acc = vm.dot(&lane_a, &lane_b);

    // Closed-form tail weight on bits `320..512`, skipping `packed_gf64_slots` and respecting `tail_lane_range`!
    let (t_start, t_end) = reg.tail_lane_range();
    if t_start >= t_end {
        return alg_acc;
    }
    let slot_tail_dot = if reg.packed_gf64_slots == 0 {
        vm.eq_eval(tau_tail_slot, rho_slot)
    } else {
        let mut dot = vm.eq_eval(tau_tail_slot, rho_slot);
        let mut mask = reg.packed_gf64_slots;
        let n_slots = reg.num_slots();
        while mask != 0 {
            let s = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if s < n_slots {
                let et = vm.eq_at_index(tau_tail_slot, s);
                dot = vm.fma(et, eq_rho_slot[s], dot);
            }
        }
        dot
    };
    let lane_tail_dot = if t_start == 0 && t_end == reg.num_lanes() {
        vm.eq_eval(tau_tail_lane, rho_lane)
    } else {
        vm.eq_shifted_range(tau_tail_lane, rho_lane, t_start, t_start, t_end - t_start)
    };
    let sl_tail = vm.mul(slot_tail_dot, lane_tail_dot);
    let tail_acc = vm.mul(tail_bit_factor, sl_tail);
    vm.xor(alg_acc, tail_acc)
}

#[test]
fn parent_compiler_reports_first_exhausted_resource() {
    let vk = crate::StepVk::build();
    let check = |resource, shrink: fn(&mut EvalVmGeometry)| {
        let mut geom = vk.vm_program.geom.clone();
        shrink(&mut geom);
        let err = try_compile_parent_verifier_vm(&vk.layout, &vk.segs, &vk.batch_sys, &vk.slots, &vk.spec, geom)
            .unwrap_err();
        assert_eq!(err.resource, resource);
    };
    check("constants", |geom| geom.const_slots.clear());
    check("assertions", |geom| geom.assert_ranges.clear());
    check("Mul2", |geom| geom.mul2_banks.clear());
    check("Fma2", |geom| {
        geom.fma2_banks.clear();
        geom.xor7_banks.clear();
        // A spare pair can still compute a*b + c*1.
        geom.dot2_pair_banks.clear();
    });
}

#[test]
fn wide_wiring_matches_direct_terminal_query() {
    check_wiring(false);
}

#[test]
fn irregular_wiring_matches_direct_terminal_query() {
    check_wiring(true);
}

#[cfg(test)]
fn check_wiring(irregular: bool) {
    use dsig_binfield::poly::eq_table;
    use dsig_field::rng::SplitMix64;
    use dsig_slab::word_ops::WordLin;

    // Include disjoint runs, duplicate terms, both signs of delta, a
    // column in the upper half, and an isolated irregular term.
    let mut sys = WordSystem::new(1024);
    for i in 0..512 {
        let mut left = WordLin::shifted(i + 512, ShiftOp::Rotr64(41));
        if i == 140 {
            left.terms.extend([(23, ShiftOp::Id), (23, ShiftOp::Id), (1, ShiftOp::Sll(3))]);
        }
        if irregular && i < 48 {
            // Repeated and nested word sets, a branch from the
            // common prefix and a lane permutation on multiple sides.
            for w in 0..=(i / 2) {
                left.terms.push((w, ShiftOp::Sar(63)));
            }
            let op = ShiftOp::LaneRot32 {
                src_hi: i & 1 != 0,
                dst_hi: i & 2 != 0,
                rotr: if i & 8 != 0 { 0 } else { 13 },
                sll1: i & 4 != 0,
            };
            left.terms.push((i + 1, op));
            left.terms.push((i + 2, ShiftOp::Rotr32((i & 31) as u8)));
            if i % 4 == 0 {
                left.terms.push((89, ShiftOp::Sar(63)));
            }
        }
        let mid = if (30..99).contains(&i) || i >= 219 { WordLin::word(i - 27) } else { WordLin::zero() };
        sys.push_lin(&left, &mid, &WordLin::word(i + 1));
    }
    let layout = Layout::new(&[("arena", if irregular { 24 } else { 22 })]).unwrap();
    let seg = layout.id("arena").unwrap();
    let geom = if irregular {
        EvalVmGeometry::single_segment(seg, 12, 8, 4, 16, 1300, 1316, 700, 2016, 500, 2516, 500, 0, 0, 7, 0)
    } else {
        EvalVmGeometry::single_segment(seg, 10, 8, 4, 16, 480, 496, 128, 624, 128, 752, 256, 0, 0, 7, 0)
    };
    let mut vm = EvalVmBuilder::new(geom);
    let slots: Vec<SlotId> = (0..34).collect();
    let weight = if irregular { irregular_batch_weight } else { wide_batch_weight };
    let singleton = irregular.then(|| {
        let mut tiny = WordSystem::new(1);
        tiny.push_lin(&WordLin::word(0), &WordLin::zero(), &WordLin::zero());
        weight(&mut vm, &tiny, &[], &[], &slots[19..25], &slots[25..31], [31, 32, 33]) as usize
    });
    let out = weight(
        &mut vm, &sys, &slots[..9], &slots[9..19], &slots[19..25], &slots[25..31], [31, 32, 33],
    ) as usize;
    let program = vm.try_finish().unwrap();
    let mut rng = SplitMix64::new(92);
    for _ in 0..3 {
        let mut table = vec![0u64; layout.words()];
        let point: Vec<_> = (0..slots.len()).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        for (i, &v) in point.iter().enumerate() {
            RowBinExtRegion::write_slot(&mut table[layout.word_range(seg)], 3, i >> 3, i & 7, v);
        }
        program.execute(&layout, &mut table);
        let got = RowBinExtRegion::read_slot(&table[layout.word_range(seg)], 3, out >> 3, out & 7);
        if let Some(k) = singleton {
            let value = RowBinExtRegion::read_slot(&table[layout.word_range(seg)], 3, k >> 3, k & 7);
            assert_eq!(value, point[31] * dsig_binfield::poly::eq_eval(&point[19..25], &point[25..31]));
        }
        let rows = eq_table(&point[..9]);
        let cols = eq_table(&point[9..19]);
        let r = eq_table(&point[19..25]);
        let rho = eq_table(&point[25..31]);
        let mut direct = BinExt::ZERO;
        for (i, er) in rows.iter().enumerate() {
            for side in 0..3 {
                for &term in sys.row_terms(i, side) {
                    let shift = crate::structured::shift_bilinear(term.shift_op(), &r, &rho);
                    direct ^= *er * cols[term.word_index()] * shift * point[31 + side];
                }
            }
        }
        assert_eq!(got, direct);
    }
}

//! Complete static verification key ([`StepVk`]) and witness synthesizer
//! ([`synthesize_step_witness`]) for the flat block-wide linear IVC. The step relation (called
//! `SpineStep` below) is `64` receipts absorbed into a receipt chain ([`crate::receipt_step`])
//! plus the recursive verifier.

use std::collections::BTreeMap;

use dsig_binfield::merkle::{hash_leaf_ext, hash_leaf_gf64};
use dsig_binfield::pcs::{BinPcsParams, OpenedFibers, Subspaces, powers_alpha};
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::keccak::{
    DOMAIN_GATE_TABLE, DOMAIN_LEAF, DOMAIN_NODE, DOMAIN_RECEIPT_CHAIN, Digest, hash_node, keccak_p,
};
use dsig_slab::self_shout::SelfShoutCo;
use dsig_slab::word_ops::{ShiftOp, WordSystem};
use dsig_slab::{Bits, KeccakCo, Layout, SegId};

use crate::bshout::{BinExtShoutSpec, BinExtShoutValRange};
use crate::circuit_layout::{
    AUX_BSHOUT_PROD_BASE, AUX_CANOPY_PROD_BASE, AUX_EQ_A_LO_BASE,
    AUX_ZPK_BASE, CANOPY_CONST_BLOCK_BITS, CANOPY_LEAVES, CANOPY_PROG_BASE, CANOPY_Q_TAIL_BASES,
    CANOPY_VM_BASE_LANE, CANOPY_VM_LANES, CANOPY0_ARENA_BASE, CANOPY1_ARENA_BASE, CTRL_BASE_MASK,
    CTRL_H_CARRY, CTRL_NZ_BIT, CTRL_NZ_MASK, CTRL_OR1, CTRL_OR2, CTRL_OR4, CTRL_OR8, CTRL_OR16,
    CTRL_OR32, CTRL_POW_NONCE, CTRL_POW_SQZ, CTRL_PREV_STATE, CTRL_TX_CARRY, CTRL_ZERO_WORD,
    FOLD0_VM_BASE, FOLD0_VM_LANES, KG_VM_BASE_LANE, KG_VM_LANES, KeccakPlan, ParentProofInput, RECEIPT_PERMS,
    ParentSlots, ParentTranscriptTrace, STEP_BIT_VARS, STEP_BSHOUT_D, STEP_BSHOUT_DV,
    STEP_BSHOUT_DYN_END, STEP_BSHOUT_LOG_K, STEP_BSHOUT_LOG_N, STEP_CANOPY_D, STEP_CANOPY_DV,
    STEP_D_FINAL, STEP_D0, STEP_FINAL_VARS, STEP_HEIGHT0, STEP_WORD_VARS, STEP_KECCAK_INSTANCES,
    STEP_KECCAK_LOG_INSTANCES, STEP_LOG_INV_RATE, STEP_MERKLE0_LEVELS, STEP_MERKLE1_LEVELS,
    STEP_MIN_LINK_DIMS, STEP_POW_BITS, STEP_Q, STEP_R4FFT_LAYERS, STEP_TOTAL_FOLDS,
    SW_CTRL_LANE, SW_DIGESTS_LANE, SW_PARENT_BYTES_LANE, SW_PARENT_WORDS_LANE, SW_PVK_IN_LANE,
    SW_Q_LANE_BASE, SW_ROOTS_LANE, SW_SELF_WORDS_LANE, SW_TAIL_LANE, SW_TRANSPOSE_BASE,
    SW_TW_LANE_BASE, SW_W_FIB_ADDR, SW_W_OFF1, SW_W_POS0, SW_W_POS0_SH, SW_W_POS1, SW_W_QCARRY,
    SW_W_QIDX, SW_W_RAW_Q, SW_W_TOP0, SW_W_TOP1, SW_W_TW0_BASE, SW_W_TW0_SUB, SW_W_TW5_ALIGNED,
    SW_L_LANE_BASE, SW_W_L, SW_W_L_SH, SW_W_L_T0, SW_W_L_T1, SW_W_TW5_POS0, SW_W_TW5_T0, SW_W_TW5_T1, SW_W_TW5_T2, StepGadgets, StepSegs, SumcheckMap,
    WF_PAIR_BASE, build_fixed_coprocessors, build_genesis_dummy_parent, build_step_layout,
    build_step_pcs_params, record_parent_transcript,
};
use crate::circuit_vm::compile_parent_verifier_vm;
use crate::fft_gkr::{eval_additive_fft_layers, write_planar_cw};
use crate::gadgets::{
    KECCAK_GKR_LAYERS, KECCAK_RC_BITS, KeccakGkrCompactLayout, KeccakLayerInputs,
    emit_sumcheck_deg2_lagrange_rows, emit_sumcheck_deg2_rows, emit_sumcheck_deg3_rows,
    emit_sumcheck_deg4_monomial_rows, emit_sumcheck_gruen_rows, extract_ring_frob_factors,
    fill_sumcheck_deg2, fill_sumcheck_deg2_boundary, fill_sumcheck_deg2_lagrange,
    fill_sumcheck_deg2_lagrange_boundary, fill_sumcheck_deg3, fill_sumcheck_deg3_boundary,
    fill_sumcheck_deg4_monomial, fill_sumcheck_deg4_monomial_boundary, fill_sumcheck_gruen,
    fill_sumcheck_gruen_boundary, subspace_g0_invs,
};
use crate::ring_frob_gkr::{RF_I_VARS, RF_WORD_VARS};
use crate::receipt_step::{
    ABSORB_AMT_IN, ABSORB_AMT_OUT, ABSORB_ASSET, ABSORB_ERA, ABSORB_NET_NEXT, ABSORB_NULLIFIER,
    BushelReceipt, ReceiptChainTip, ReceiptStepError, SLOT_AMT_IN, SLOT_AMT_OUT, SLOT_ANCHOR_ERA,
    SLOT_ASSET, SLOT_ERA, SLOT_NET, SLOT_NET_NEXT, SLOT_NULLIFIER, SLOT_NULLIFIER_PREV,
    absorb_permutations, execute_receipt_batch,
};
use crate::stmt::{BATCH_LANES, STEP_STMT_WORDS, StepStmt, digest_to_words, state_to_words};
use crate::structured::{
    CrossSegMask, LinkRangeRule, LinkTripleRule, RowBinExtLin, RowBinExtRegion, RowBinExtTerm,
    StructWordLin, StructWordRegion, StructWordTerm,
};
use crate::transcript_tape::{
    ConstBytesTable, HK_WORDS, RATE_WORDS, RefillEvalSpec, SqueezeCheckSpec, TranscriptCheckSpec,
    pow_ext,
};
use crate::unified::UnifiedStepSpec;
use crate::vm::{EvalVmGeometry, EvalVmProgram, SlotId, VmAssertRange, VmLaneBank};

/// Static verification key shared identically across every height `h = 0, 1, 2, ...` of `SpineStep` IVC.
#[derive(Clone, Debug)]
pub struct StepVk {
    pub layout: Layout,
    pub segs: StepSegs,
    pub pcs_params: BinPcsParams,
    pub batch_sys: WordSystem,
    pub keccak_co: KeccakCo,
    pub canopy_co: SelfShoutCo,
    pub slots: ParentSlots,
    pub gadgets: StepGadgets,
    pub keccak_plan: KeccakPlan,
    pub spec: UnifiedStepSpec,
    pub vm_program: EvalVmProgram,
    /// Query range layout inside `bshout_ind`: `[0..200]` dynamic fiber, `[200..q_rc_end]` Keccak RC bits,
    /// `[q_zpk_start..q_eqa_start]` `Z_PK`, `[q_eqa_start..q_vm_start]` `EQ_A_LO`, `[q_vm_start..q_end]` `EvalVm`.
    pub q_rc_start: usize,
    pub q_zpk_start: usize,
    pub q_zpk_lanes: usize,
    pub q_eqa_start: usize,
    pub q_vm_start: usize,
    pub q_end: usize,
    /// Number of 64-bit `ConstBytesTable` words at `prog_words[0..const_bytes_words]`.
    pub const_bytes_words: usize,
    /// Number of 64-bit `P_w` words packing static `bshout_ind[200..q_end]` addresses (`4` per word, padded to 16).
    pub pw_words: usize,
    /// Static `[const_bytes || P_w || const_pool]` words written into `canopy[CANOPY_PROG_BASE..]` and hashed by `P_PROG`.
    pub prog_words: Vec<u64>,
    pub spec_digest: Digest,
    pub prog_digest: Digest,
    pub step_vk_digest: Digest,
}

/// Errors returned during witness synthesis, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepError {
    BadStatement(&'static str),
    BadParent(&'static str),
    /// The receipts do not extend the chain, or a tip's opening is not its root's preimage.
    Receipt(ReceiptStepError),
    WitnessCheck(String),
    Prover(String),
    Verifier(String),
    Codec,
}

/// Exact 50-byte digest of `words` (`16 * n_prog` words) matching the in-circuit `P_PROG` Keccak sponge!
pub fn hash_prog_words(words: &[u64]) -> Digest {
    assert!(!words.is_empty() && words.len().is_multiple_of(16));
    let n_blocks = words.len() / 16;
    let mut state = [0u64; 25];
    for blk in 0..n_blocks {
        for w in 0..16 {
            state[w] ^= words[blk * 16 + w];
        }
        if blk + 1 == n_blocks {
            state[16] ^= (DOMAIN_GATE_TABLE as u64) | (0x80u64 << 56);
        }
        keccak_p(&mut state, 12);
    }
    let mut out = [0u8; 50];
    for w in 0..6 {
        out[8 * w..8 * w + 8].copy_from_slice(&state[w].to_le_bytes());
    }
    let tail = (state[6] as u16).to_le_bytes();
    out[48] = tail[0];
    out[49] = tail[1];
    out
}

/// Pack a 50-byte `left` and 50-byte `right` digest into a 17-word `hash_node` Keccak rate input.
#[inline]
fn pack_hash_node_input(left: &[u64; 7], right: &[u64; 7]) -> [u64; 25] {
    let mut st = [0u64; 25];
    st[..6].copy_from_slice(&left[..6]);
    st[6] = (left[6] & 0xFFFF) | (right[0] << 16);
    for k in 0..5 {
        st[7 + k] = (right[k] >> 48) | (right[k + 1] << 16);
    }
    st[12] = (right[5] >> 48) | ((right[6] & 0xFFFF) << 16) | ((DOMAIN_NODE as u64) << 32);
    st[16] = 0x80u64 << 56;
    st
}

#[inline]
fn compute_add1_carry(x: u64) -> u64 {
    let mut c = 1u64;
    for b in 0..63u32 {
        if ((x >> b) & 1) == 1 && ((c >> b) & 1) == 1 {
            c |= 1u64 << (b + 1);
        }
    }
    c
}

/// Build the fixed multi-bank [`EvalVmGeometry`] across `alg_main`, `fold0`, `alg_aux`,
/// co-resident `keccak_gkr` & `canopy` tails, and `alg_vm1..3`.
fn build_vm_geometry(segs: &StepSegs, slots: &ParentSlots) -> EvalVmGeometry {
    let mut mirror_cur = slots.vm_lane_start;
    let mut alloc_mirror = |n: usize| -> usize {
        let s = mirror_cur;
        mirror_cur += n;
        s
    };

    // External `Mul2` (`8,192` lanes in `alg_vm1` -> `4,096` mirrors).
    let ext_mul2 = vec![VmLaneBank {
        seg: segs.alg_vm1,
        lane_vars: 13,
        lane_start: 0,
        num_lanes: 8192,
        mirror_lane_start: alloc_mirror(4096),
    }];

    // External `Dot2` (`4,096` in `alg_vm2` + `768` in `fold0` = `4,864` lanes -> `608` mirrors).
    let ext_dot2 = vec![
        VmLaneBank {
            seg: segs.alg_vm2,
            lane_vars: 12,
            lane_start: 0,
            num_lanes: 4096,
            mirror_lane_start: alloc_mirror(512),
        },
        VmLaneBank {
            seg: segs.fold0,
            lane_vars: 12,
            lane_start: FOLD0_VM_BASE,
            num_lanes: FOLD0_VM_LANES,
            mirror_lane_start: alloc_mirror(FOLD0_VM_LANES / 8),
        },
    ];

    // External `Dot2Pair` (`1,024` in `canopy` + `512` in `alg_vm3` = `1,536` lanes -> `192` mirrors).
    let ext_dot2_pair = vec![
        VmLaneBank {
            seg: segs.canopy,
            lane_vars: 12,
            lane_start: CANOPY_VM_BASE_LANE,
            num_lanes: CANOPY_VM_LANES,
            mirror_lane_start: alloc_mirror(CANOPY_VM_LANES / 8),
        },
        VmLaneBank {
            seg: segs.alg_vm3,
            lane_vars: 12,
            lane_start: 0,
            num_lanes: 512,
            mirror_lane_start: alloc_mirror(64),
        },
    ];

    // External `EqStep` (`256` in `keccak_gkr` + `128` in `alg_vm3` = `384` lanes -> `48` mirrors).
    let ext_eq2 = vec![
        VmLaneBank {
            seg: segs.keccak_gkr,
            lane_vars: 10,
            lane_start: KG_VM_BASE_LANE,
            num_lanes: KG_VM_LANES,
            mirror_lane_start: alloc_mirror(KG_VM_LANES / 8),
        },
        VmLaneBank {
            seg: segs.alg_vm3,
            lane_vars: 12,
            lane_start: 512,
            num_lanes: 128,
            mirror_lane_start: alloc_mirror(16),
        },
    ];

    // External `Xor7` (`640` in `alg_vm3` -> `80` mirrors).
    let ext_xor7 = vec![VmLaneBank {
        seg: segs.alg_vm3,
        lane_vars: 12,
        lane_start: 640,
        num_lanes: 640,
        mirror_lane_start: alloc_mirror(80),
    }];

    // External `Fma2` (`2,048` in `alg_vm3` -> `512` mirrors).
    let ext_fma2 = vec![VmLaneBank {
        seg: segs.alg_vm3,
        lane_vars: 12,
        lane_start: 1280,
        num_lanes: 2048,
        mirror_lane_start: alloc_mirror(512),
    }];

    // Local banks in the remaining `alg_main` lanes (`mirror_cur .. 8,192`).
    let mut local_cur = mirror_cur;
    fn alloc_local(cur: &mut usize, seg: SegId, n: usize) -> VmLaneBank {
        let s = *cur;
        *cur += n;
        assert!(*cur <= 8192, "alg_main local VM bank overflow: {} > 8192", *cur);
        VmLaneBank { seg, lane_vars: 13, lane_start: s, num_lanes: n, mirror_lane_start: 0 }
    }

    let rem = 8192 - local_cur;
    assert!(rem >= 40, "insufficient alg_main local lanes: {rem} (mirror_cur={mirror_cur})");
    let mul2_n = (rem / 2).max(16);
    let mul2_local = alloc_local(&mut local_cur, segs.alg_main, mul2_n);
    let fma2_rem = 8192 - local_cur;
    let fma2_local = alloc_local(&mut local_cur, segs.alg_main, fma2_rem);

    let mut mul2_banks = ext_mul2;
    mul2_banks.push(mul2_local);
    let mut fma2_banks = ext_fma2;
    fma2_banks.push(fma2_local);

    let assert_ranges = slots
        .assert_ranges
        .iter()
        .map(|&(lane_start, lane_count, slot_idx)| VmAssertRange { lane_start, lane_count, slot_idx })
        .collect();

    EvalVmGeometry {
        arena_seg: segs.alg_main,
        arena_lane_vars: 13,
        const_slots: slots.const_slots.clone(),
        mul2_banks,
        dot2_banks: ext_dot2,
        dot2_pair_banks: ext_dot2_pair,
        eq2_banks: ext_eq2,
        xor7_banks: ext_xor7,
        fma2_banks,
        assert_ranges,
        nz_bit_lane: slots.nz_bit_lane,
        nz_bit_slot: slots.nz_bit_slot as u32,
    }
}

impl StepVk {
    /// Build the canonical static `bit_vars = 26` [`StepVk`] in a single deterministic pass!
    pub fn build() -> Self {
        let (layout, segs) = build_step_layout();
        let pcs_params = build_step_pcs_params();
        let (batch_sys, keccak_co, canopy_co) = build_fixed_coprocessors(&layout, &segs);
        let slots = ParentSlots::build();
        let gadgets = StepGadgets::build(&segs);
        let geom = build_vm_geometry(&segs, &slots);

        // 1. Replay the dummy parent transcript to capture exact static `(t_abs, t_refill, refills, const_runs, witness_spans, squeeze_dst_spans)`.
        let dummy_parent = build_genesis_dummy_parent([0u8; 50]);
        let trace = record_parent_transcript(
            &layout,
            &segs,
            &pcs_params,
            &batch_sys,
            &slots,
            &[0u8; 50],
            &dummy_parent,
        )
        .expect("dummy parent transcript");

        let t_abs = trace.recorded.absorb_inputs.len();
        let t_refill = trace.recorded.squeeze_inputs.len();
        assert!(t_refill <= SW_CTRL_LANE, "t_refill={t_refill} > SW_CTRL_LANE={SW_CTRL_LANE}");

        // 1b. Deduplicate all transcript constant byte slices into a `P_PROG`-pinned `ConstBytesTable` in `canopy`!
        let (const_bytes_table, const_bytes_words_vec) = ConstBytesTable::from_const_runs(
            segs.canopy,
            CANOPY_PROG_BASE,
            CANOPY_CONST_BLOCK_BITS,
            &trace.recorded.const_runs,
        );
        let const_bytes_words = const_bytes_words_vec.len();

        // 2. Build `BinExtShoutSpec` val_sources & exact `n_prog` BEFORE compiling `EvalVmProgram`!
        let mut bshout_val_sources: Vec<BinExtShoutValRange> = Vec::new();
        // [0..STEP_Q]: dynamic Stage 0 -> Stage 1 fiber consistency (`alg_main` `dyn_fiber_lane_start`, `slot 7`).
        bshout_val_sources.push(BinExtShoutValRange {
            q_start: 0,
            count: STEP_BSHOUT_DYN_END,
            seg: segs.alg_main,
            lane_vars: 13,
            slot_vars: 3,
            lane_start: slots.dyn_fiber_lane_start,
            slot_idx: 7,
        });
        let q_rc_start = STEP_BSHOUT_DYN_END;
        // [STEP_Q..+84]: pin all `7 * 12 = 84` `KeccakGkrCompactLayout` `RC` bits in `keccak_gkr` (`lane_vars=4, slot_vars=9`)!
        let mut cur_q = q_rc_start;
        for k in 0..7usize {
            bshout_val_sources.push(BinExtShoutValRange {
                q_start: cur_q,
                count: KECCAK_GKR_LAYERS,
                seg: segs.keccak_gkr,
                lane_vars: KeccakGkrCompactLayout::LANE_VARS,
                slot_vars: KeccakGkrCompactLayout::SLOT_VARS,
                lane_start: 0,
                slot_idx: KeccakGkrCompactLayout::SLOT_RC_BITS + k,
            });
            cur_q += KECCAK_GKR_LAYERS;
        }
        // `Z_PK` (`8 * q_zpk_lanes`) and `EQ_A_LO` (`8 * q_zpk_lanes`) in `alg_aux` (`lane_vars = 12`).
        let q_zpk_lanes = t_refill.div_ceil(8);
        let q_zpk_start = cur_q;
        for s in 0..8usize {
            bshout_val_sources.push(BinExtShoutValRange {
                q_start: cur_q,
                count: q_zpk_lanes,
                seg: segs.alg_aux,
                lane_vars: 12,
                slot_vars: 3,
                lane_start: AUX_ZPK_BASE,
                slot_idx: s,
            });
            cur_q += q_zpk_lanes;
        }
        let q_eqa_start = cur_q;
        for s in 0..8usize {
            bshout_val_sources.push(BinExtShoutValRange {
                q_start: cur_q,
                count: q_zpk_lanes,
                seg: segs.alg_aux,
                lane_vars: 12,
                slot_vars: 3,
                lane_start: AUX_EQ_A_LO_BASE,
                slot_idx: s,
            });
            cur_q += q_zpk_lanes;
        }
        let q_vm_start = cur_q;
        let q_end = geom.emit_bshout_val_ranges(q_vm_start, &mut bshout_val_sources);
        assert!(q_end <= (1usize << STEP_BSHOUT_LOG_N), "bshout overflow: {q_end} > {}", 1usize << STEP_BSHOUT_LOG_N);

        // Compute exact `pw_words` (`4`-packed static `bshout_ind[200..q_end]`, padded to multiple of 16)
        // and `n_prog` (`P_PROG` hashing `[const_bytes || P_w || const_pool[0..160]]` at 16 words/perm).
        let static_q_cnt = q_end - STEP_BSHOUT_DYN_END;
        let pw_lanes = static_q_cnt.div_ceil(4);
        let pw_words = pw_lanes.next_multiple_of(16);
        let const_words_in_canopy = geom.max_consts() * 8; // `160 * 8 = 1,280` words (multiple of 16!)
        let total_prog_words = const_bytes_words + pw_words + const_words_in_canopy;
        assert!(
            CANOPY_PROG_BASE + total_prog_words <= CANOPY_VM_BASE_LANE * 64,
            "canopy prog overflow: {} > {}",
            CANOPY_PROG_BASE + total_prog_words,
            CANOPY_VM_BASE_LANE * 64
        );
        let n_prog = total_prog_words / 16;

        let kp = KeccakPlan::build(t_abs, t_refill, n_prog);

        // 3. Build ALL 6 `StructWordRegion`s (`keccak`, `words`, `wf_reg`, `cq_reg`, `cq_tail_reg`, `bshout_ind`).
        let subs = Subspaces::new(STEP_D0, STEP_WORD_VARS + 1);
        let g0_invs = subspace_g0_invs(STEP_D0, STEP_WORD_VARS + 1);

        let word_regions = build_word_regions(&segs, &kp, &subs, const_bytes_words, pw_lanes);

        // 4. Build ALL 9 `RowBinExtRegion`s (`fold0`, `alg_main`, `alg_aux`, `keccak_gkr`, `keccak_gkr_vm`, `canopy_vm`, `alg_vm1..3`).
        let binext_regions = build_binext_regions(&segs, &slots, &gadgets, &geom, &subs, &g0_invs);

        // 5. Build ALL `LinkRangeRule`s and `LinkTripleRule`s (squeezed words handled by `SqueezeCheckSpec`!).
        let (link_ranges, link_triples) =
            build_links(&segs, &slots, &gadgets, &geom, &kp, const_bytes_words, pw_words);

        // 6. Build `dynamic_positions` (the 17 `u64` words of `self_stmt.to_words()` in `SW_SELF_WORDS_LANE`).
        let sw_start = layout.word_range(segs.words).start;
        let dynamic_positions: Vec<usize> = (0..STEP_STMT_WORDS)
            .map(|i| sw_start + SW_SELF_WORDS_LANE * 32 + i)
            .collect();

        // 7. Assemble final `UnifiedStepSpec` (100% frozen before compiling `EvalVmProgram`!).
        let bshout_spec = BinExtShoutSpec {
            arena_seg: segs.alg_main,
            log_k: STEP_BSHOUT_LOG_K,
            ind_seg: segs.bshout_ind,
            log_n: STEP_BSHOUT_LOG_N,
            val_sources: bshout_val_sources,
        };
        let refill_eval_spec = RefillEvalSpec {
            data_seg: segs.alg_aux,
            data_lane_vars: 12,
            zpk_lane_start: AUX_ZPK_BASE,
            eq_a_lo_lane_start: AUX_EQ_A_LO_BASE,
            scalar_seg: segs.alg_main,
            scalar_lane_vars: 13,
            eta_loc: slots.re_eta_loc,
            rho_kl_locs: slots.re_rho_kl_locs.clone(),
            c_pad_sum_loc: slots.re_c_pad_sum_loc,
            w_out_refill_loc: slots.re_w_out_refill_loc,
            w_a_sum_loc: slots.re_w_a_sum_loc,
            t_abs,
            t_refill,
            a_hi_runs: RefillEvalSpec::runs_from_refills(&trace.recorded.refills),
        };
        let transcript_spec = TranscriptCheckSpec {
            keccak_seg: segs.keccak,
            hk_seg: segs.words,
            hk_base_word: 0,
            hk_stride_words: 32,
            tail_seg: segs.words,
            tail_base_word: SW_TAIL_LANE * 32,
            t_abs,
            t_refill,
            tail_len: trace.recorded.tail_len,
            refills: trace.recorded.refills.clone(),
            const_runs: Vec::new(),
            const_bytes_table: Some(const_bytes_table),
            witness_spans: TranscriptCheckSpec::coalesce_spans(&trace.recorded.witness_spans),
        };
        let squeeze_spec = SqueezeCheckSpec {
            keccak_seg: segs.keccak,
            t_abs,
            refill_runs: SqueezeCheckSpec::coalesce_refill_used(&trace.recorded.refill_used_words),
            dst_spans: SqueezeCheckSpec::coalesce_dst_spans(&trace.squeeze_dst_spans),
        };

        let spec = UnifiedStepSpec {
            word_regions,
            binext_regions,
            link_ranges,
            link_triples,
            dynamic_positions,
            min_link_dims: STEP_MIN_LINK_DIMS,
            bshout: Some(bshout_spec),
            ring_frob: Some(gadgets.ring_frob),
            fft_gkr: Some(gadgets.fft_gkr),
            refill_eval: Some(refill_eval_spec),
            transcript: Some(transcript_spec),
            squeeze: Some(squeeze_spec),
        };
        spec.validate(&layout).expect("valid UnifiedStepSpec");
        assert_eq!(spec.max_outer_vars(), crate::circuit_layout::STEP_OUTER_VARS);
        let (rv, lv, pv) = spec.link_dims();
        assert_eq!(rv, STEP_MIN_LINK_DIMS[0], "link r_vars exceeded ceiling ({rv})");
        assert_eq!(lv, STEP_MIN_LINK_DIMS[1], "link l_vars exceeded ceiling ({lv})");
        assert_eq!(pv, STEP_MIN_LINK_DIMS[2], "link p_vars exceeded ceiling ({pv})");

        // 8. Compile static `EvalVmProgram` against the frozen `spec`!
        let vm_program = compile_parent_verifier_vm(&layout, &segs, &batch_sys, &slots, &spec, geom);

        // 9. Pack `[const_bytes || P_w || const_pool]` into `prog_words`, compute `spec_digest`, `prog_digest`, and `step_vk_digest`!
        let static_addrs = build_static_bshout_addrs(
            &slots,
            &vm_program,
            &trace.recorded.refills,
            q_zpk_lanes,
        );
        assert_eq!(static_addrs.len(), static_q_cnt);

        let zero_slot = vm_program.geom.zero_slot() as usize;
        let mut prog_words = vec![0u64; total_prog_words];
        prog_words[..const_bytes_words].copy_from_slice(&const_bytes_words_vec);
        for (j, chunk) in static_addrs.chunks(4).enumerate() {
            let mut w = 0u64;
            for r in 0..4usize {
                let addr = chunk.get(r).copied().unwrap_or(zero_slot);
                assert!(addr < (1usize << STEP_BSHOUT_LOG_K));
                w |= (addr as u64) << (16 * r);
            }
            prog_words[const_bytes_words + j] = w;
        }
        for (ci, val) in vm_program.const_pool.iter().enumerate() {
            let base = const_bytes_words + pw_words + ci * 8;
            for limb in 0..5 {
                prog_words[base + limb] = val.0[limb].0;
            }
        }

        let spec_digest = spec.spec_digest();
        let prog_digest = hash_prog_words(&prog_words);
        let step_vk_digest = hash_node(&spec_digest, &prog_digest);

        Self {
            layout,
            segs,
            pcs_params,
            batch_sys,
            keccak_co,
            canopy_co,
            slots,
            gadgets,
            keccak_plan: kp,
            spec,
            vm_program,
            q_rc_start,
            q_zpk_start,
            q_zpk_lanes,
            q_eqa_start,
            q_vm_start,
            q_end,
            const_bytes_words,
            pw_words,
            prog_words,
            spec_digest,
            prog_digest,
            step_vk_digest,
        }
    }
}

/// Assemble the exact static `bshout_ind` query addresses `[200 .. q_end]` (RC bits + `Z_PK` + `EQ_A_LO` + `EvalVm`).
fn build_static_bshout_addrs(
    slots: &ParentSlots,
    vm_program: &EvalVmProgram,
    refills: &[crate::transcript_tape::RefillMeta],
    q_zpk_lanes: usize,
) -> Vec<usize> {
    let zero_slot = vm_program.geom.zero_slot() as usize;
    let one_slot = vm_program.geom.const_slots[1] as usize;
    debug_assert_eq!(vm_program.const_pool[0], BinExt::ZERO);
    debug_assert_eq!(vm_program.const_pool[1], BinExt::ONE);

    let mut addrs = Vec::new();
    // 1. `KeccakGkrLayout` `RC` bits (`7` slots x `12` layers).
    for k in 0..7usize {
        for l_idx in 0..KECCAK_GKR_LAYERS {
            let rc = dsig_field::keccak::RC[23 - l_idx];
            let bit = ((rc >> KECCAK_RC_BITS[k]) & 1) == 1;
            addrs.push(if bit { one_slot } else { zero_slot });
        }
    }
    // 2. `Z_PK` (`8` slots x `q_zpk_lanes`, reading `Z_POW[rf.p_k]` at `(z_pow_lane_start + p_k, 6)`).
    for s in 0..8usize {
        for lane_off in 0..q_zpk_lanes {
            let k = (lane_off << 3) | s;
            let addr = if k < refills.len() {
                SumcheckMap::slot_of(slots.z_pow_lane_start + refills[k].p_k, 6) as usize
            } else {
                zero_slot
            };
            addrs.push(addr);
        }
    }
    // 3. `EQ_A_LO` (`8` slots x `q_zpk_lanes`, reading `eq_rho_kl_lo[rf.a_k & 63]`).
    for s in 0..8usize {
        for lane_off in 0..q_zpk_lanes {
            let k = (lane_off << 3) | s;
            let addr = if k < refills.len() {
                slots.eq_rho_kl_lo.entry_slot(refills[k].a_k & 63) as usize
            } else {
                zero_slot
            };
            addrs.push(addr);
        }
    }
    // 4. `EvalVmProgram` operand & assertion query addresses.
    addrs.extend(vm_program.bshout_query_addrs());
    addrs
}

/// Build the 6 [`StructWordRegion`]s (`keccak`, `words`, `wf_reg`, `cq_reg`, `cq_tail_reg`, `bshout_ind`).
fn build_word_regions(
    segs: &StepSegs,
    kp: &KeccakPlan,
    subs: &Subspaces,
    const_bytes_words: usize,
    pw_lanes: usize,
) -> Vec<StructWordRegion> {
    let q = STEP_Q;
    let out_off = STEP_KECCAK_INSTANCES as i32; // Shift from Input lane `p` to Output lane `8192 + p`.

    let m_tot = STEP_MERKLE0_LEVELS + STEP_MERKLE1_LEVELS; // 18
    let m_interleaved_mux = 2 * STEP_MERKLE1_LEVELS + 1; // 15 (`m0[0..=7]` + `m1[0..7]`)
    let m_tail_mux = m_tot - m_interleaved_mux; // 3 (`m0[8..11]`)
    let keccak_lane_vars = STEP_KECCAK_LOG_INSTANCES + 1; // 15

    // --------------------------------------------------------------------------------------------
    // Region 0: `keccak` (`lane_vars = 15`, `word_vars = 5`, `row_vars = 6` -> `outer_vars = 27`)
    // --------------------------------------------------------------------------------------------
    let zero_cap_len = (kp.k_rcpt_b0 + RECEIPT_PERMS) - kp.k_merkle;
    let pad_start = kp.k_merkle;
    let pad_len = (kp.k_p_vk + 1) - pad_start;
    let emit_merkle_mux = |reg: &mut StructWordRegion, start: usize, cnt: usize, prev_delta: i32, mask_off: usize| {
        let bc_full = CrossSegMask {
            seg: segs.words,
            lane_vars: 15,
            word_vars: 1,
            word_idx: 1,
            lane_base: WF_PAIR_BASE + mask_off,
            op: ShiftOp::Id,
        };
        let bc_hi16 = CrossSegMask { op: ShiftOp::Sll(48), ..bc_full };
        for w in 0..6u32 {
            let a = StructWordLin::same(w)
                .with_term(StructWordTerm::same(6 + w, ShiftOp::Srl(16)))
                .with_term(StructWordTerm::same(7 + w, ShiftOp::Sll(48)));
            let c = StructWordLin::same(w).with_term(StructWordTerm::shifted(w, ShiftOp::Id, prev_delta));
            reg.push_cross_and(start, cnt, a, bc_full, 0, c);
        }
        // Word `6` (`16` bits): `((Sll(48)(In[6]) ^ Sll(32)(In[12])) & Sll(48)(m)) ^ (Sll(48)(In[6]) ^ Sll(48)(Out[prev][6])) == 0`.
        let a6 = StructWordLin::zero()
            .with_term(StructWordTerm::same(6, ShiftOp::Sll(48)))
            .with_term(StructWordTerm::same(12, ShiftOp::Sll(32)));
        let c6 = StructWordLin::zero()
            .with_term(StructWordTerm::same(6, ShiftOp::Sll(48)))
            .with_term(StructWordTerm::shifted(6, ShiftOp::Sll(48), prev_delta));
        reg.push_cross_and(start, cnt, a6, bc_hi16, 0, c6);
    };

    let mut k_reg = StructWordRegion::new(segs.keccak, keccak_lane_vars, 5);
    k_reg.min_row_vars = 6;
    // Zero-capacity block `[k_merkle .. k_rcpt + RECEIPT_PERMS)` (`8` rows).
    for w in 17..25u32 {
        k_reg.push_xor(kp.k_merkle, zero_cap_len, StructWordLin::same(w));
    }
    // `hash_node` padding (`4` rows: `13..16 == 0`, `16 == 0x80<<56`) + `0x1B` domain (`3` rows).
    for w in 13..16u32 {
        k_reg.push_xor(pad_start, pad_len, StructWordLin::same(w));
    }
    k_reg.push_xor(pad_start, pad_len, StructWordLin::same(16).with_const(0x80u64 << 56));
    k_reg.push_xor(kp.k_merkle, m_tot * q, StructWordLin::zero().with_term(StructWordTerm::same(12, ShiftOp::Srl(32))).with_const(DOMAIN_NODE as u64));
    k_reg.push_xor(kp.k_canopy01 + 2, 510, StructWordLin::zero().with_term(StructWordTerm::same(12, ShiftOp::Srl(32))).with_const(DOMAIN_NODE as u64));
    k_reg.push_xor(kp.k_p_vk, 1, StructWordLin::zero().with_term(StructWordTerm::same(12, ShiftOp::Srl(32))).with_const(DOMAIN_NODE as u64));
    // Receipt chain 3-block RFC 9861 `TurboSHAKE256` absorb (`2` rows on `k_rcpt_b2`; Block 0 zero
    // capacity is enforced by the zero-cap block above, and Block 0->1 cap + Block 1->2 unchanged
    // rate/cap words are enforced by `LinkRangeRule`s!).
    {
        let d_rcpt = out_off + (kp.k_rcpt_b1 as i32) - (kp.k_rcpt_b2 as i32);
        k_reg.push_xor(
            kp.k_rcpt_b2,
            RECEIPT_PERMS,
            StructWordLin::same(6)
                .with_term(StructWordTerm::shifted(6, ShiftOp::Id, d_rcpt))
                .with_const(DOMAIN_RECEIPT_CHAIN as u64),
        );
        k_reg.push_xor(
            kp.k_rcpt_b2,
            RECEIPT_PERMS,
            StructWordLin::same(16)
                .with_term(StructWordTerm::shifted(16, ShiftOp::Id, d_rcpt))
                .with_const(0x80u64 << 56),
        );
    }
    // Leaf0_b3 & Leaf1_b4 domain/pad (`4` rows; unchanged words `14,15` / `13,14,15` enforced by `LinkRangeRule`s!).
    {
        let d0 = out_off + (kp.k_leaf0_b2 as i32) - (kp.k_leaf0_b3 as i32);
        k_reg.push_xor(kp.k_leaf0_b3, q, StructWordLin::same(13).with_term(StructWordTerm::shifted(13, ShiftOp::Id, d0)).with_const(DOMAIN_LEAF as u64));
        k_reg.push_xor(kp.k_leaf0_b3, q, StructWordLin::same(16).with_term(StructWordTerm::shifted(16, ShiftOp::Id, d0)).with_const(0x80u64 << 56));
        let d1 = out_off + (kp.k_leaf1_b3 as i32) - (kp.k_leaf1_b4 as i32);
        k_reg.push_xor(kp.k_leaf1_b4, q, StructWordLin::same(12).with_term(StructWordTerm::shifted(12, ShiftOp::Id, d1)).with_const(DOMAIN_LEAF as u64));
        k_reg.push_xor(kp.k_leaf1_b4, q, StructWordLin::same(16).with_term(StructWordTerm::shifted(16, ShiftOp::Id, d1)).with_const(0x80u64 << 56));
    }
    // `P_PROG` final word 16 domain/pad (`1` row; block `0` and middle blocks' word `16` + caps enforced by `LinkRangeRule`s!).
    if kp.n_prog > 1 {
        k_reg.push_xor(
            kp.k_prog + kp.n_prog - 1,
            1,
            StructWordLin::same(16)
                .with_term(StructWordTerm::shifted(16, ShiftOp::Id, out_off - 1))
                .with_const((DOMAIN_GATE_TABLE as u64) | (0x80u64 << 56)),
        );
    } else {
        k_reg.push_xor(
            kp.k_prog,
            1,
            StructWordLin::same(16).with_const((DOMAIN_GATE_TABLE as u64) | (0x80u64 << 56)),
        );
    }
    // Merkle muxes (`14` rows).
    emit_merkle_mux(&mut k_reg, kp.k_merkle, m_interleaved_mux * q, out_off - (2 * q) as i32, 0);
    emit_merkle_mux(&mut k_reg, kp.k_merkle + m_interleaved_mux * q, m_tail_mux * q, out_off - q as i32, m_interleaved_mux * q);
    // Canopy01[2..256] internal nodes (`13` rows).
    {
        let c0 = kp.k_canopy01;
        let ch_off = out_off - (c0 as i32);
        for w in 0..6u32 {
            k_reg.push_xor(c0 + 2, 254, StructWordLin::same(w).with_term(StructWordTerm::child(w, ShiftOp::Id, ch_off)));
        }
        k_reg.push_and(
            c0 + 2,
            254,
            StructWordLin::zero().with_term(StructWordTerm::child(6, ShiftOp::Id, ch_off)),
            StructWordLin::from_const(0xFFFF),
            StructWordLin::same(6).with_term(StructWordTerm::child(0, ShiftOp::Sll(16), ch_off + 1)),
        );
        for k in 0..5u32 {
            k_reg.push_xor(
                c0 + 2,
                254,
                StructWordLin::same(7 + k)
                    .with_term(StructWordTerm::child(k, ShiftOp::Srl(48), ch_off + 1))
                    .with_term(StructWordTerm::child(k + 1, ShiftOp::Sll(16), ch_off + 1)),
            );
        }
        k_reg.push_and(
            c0 + 2,
            254,
            StructWordLin::zero().with_term(StructWordTerm::child(6, ShiftOp::Sll(16), ch_off + 1)),
            StructWordLin::from_const(0xFFFF_0000),
            StructWordLin::same(12)
                .with_term(StructWordTerm::child(5, ShiftOp::Srl(48), ch_off + 1))
                .with_const((DOMAIN_NODE as u64) << 32),
        );
    }
    // Canopy01[256..512] leaf parents (`15` rows; `left[0..6]` enforced by 1 `LinkRangeRule`!).
    {
        let start = kp.k_canopy01 + 256;
        let base_pair_lane = CANOPY0_ARENA_BASE / 16;
        let mk_bc = |word_idx: u32, op: ShiftOp| CrossSegMask {
            seg: segs.canopy,
            lane_vars: 14,
            word_vars: 4,
            word_idx,
            lane_base: base_pair_lane,
            op,
        };
        k_reg.push_cross_and(
            start,
            256,
            StructWordLin::from_const(u64::MAX),
            mk_bc(6, ShiftOp::Sll(48)),
            0,
            StructWordLin::zero().with_term(StructWordTerm::same(6, ShiftOp::Sll(48))),
        );
        k_reg.push_cross_and(start, 256, StructWordLin::from_const(u64::MAX), mk_bc(6, ShiftOp::Srl(16)), 0, StructWordLin::zero());
        for k in 0..6u32 {
            k_reg.push_cross_and(
                start,
                256,
                StructWordLin::from_const(0x0000_FFFF_FFFF_FFFF),
                mk_bc(8 + k, ShiftOp::Id),
                0,
                StructWordLin::zero().with_term(StructWordTerm::same(6 + k, ShiftOp::Srl(16))),
            );
            k_reg.push_cross_and(
                start,
                256,
                StructWordLin::from_const(0xFFFF_0000_0000_0000),
                mk_bc(8 + k, ShiftOp::Id),
                0,
                StructWordLin::zero().with_term(StructWordTerm::same(7 + k, ShiftOp::Sll(48))),
            );
        }
        k_reg.push_cross_and(
            start,
            256,
            StructWordLin::from_const(u64::MAX),
            mk_bc(14, ShiftOp::Id),
            0,
            StructWordLin::zero().with_term(StructWordTerm::same(12, ShiftOp::Srl(16))).with_const((DOMAIN_NODE as u64) << 16),
        );
    }
    assert!(k_reg.rows.len() <= 64, "keccak rows exceeded 64: {}", k_reg.rows.len());

    // --------------------------------------------------------------------------------------------
    // Region 1: `words` (`lane_vars = 11`, `word_vars = 5`, `row_vars = 8` -> `outer_vars = 25`)
    // --------------------------------------------------------------------------------------------
    let mut w_reg = StructWordRegion::new(segs.words, 11, 5);
    w_reg.min_row_vars = 8;

    // 1a. Query derivation (`SW_Q_LANE_BASE .. +Q`).
    w_reg.push_and(SW_Q_LANE_BASE, q, StructWordLin::same(SW_W_RAW_Q as u32), StructWordLin::from_const((1u64 << STEP_HEIGHT0) - 1), StructWordLin::same(SW_W_POS0 as u32));
    w_reg.push_xor(SW_Q_LANE_BASE, q, StructWordLin::same(SW_W_TOP0 as u32).with_term(StructWordTerm::same(SW_W_POS0 as u32, ShiftOp::Srl(STEP_MERKLE0_LEVELS as u8))));
    w_reg.push_xor(SW_Q_LANE_BASE, q, StructWordLin::same(SW_W_POS1 as u32).with_term(StructWordTerm::same(SW_W_POS0 as u32, ShiftOp::Srl(4))));
    w_reg.push_and(SW_Q_LANE_BASE, q, StructWordLin::same(SW_W_POS0 as u32), StructWordLin::from_const(0xF), StructWordLin::same(SW_W_OFF1 as u32));
    w_reg.push_xor(SW_Q_LANE_BASE, q, StructWordLin::same(SW_W_TOP1 as u32).with_term(StructWordTerm::same(SW_W_POS1 as u32, ShiftOp::Srl(STEP_MERKLE1_LEVELS as u8))));
    // Exact `W_QIDX[q] == q`.
    w_reg.push_xor(SW_Q_LANE_BASE, 1, StructWordLin::same(SW_W_QIDX as u32));
    w_reg.push_and(SW_Q_LANE_BASE + 1, q - 1, StructWordLin::same(SW_W_QCARRY as u32), StructWordLin::from_const(1), StructWordLin::from_const(1));
    w_reg.push_and(
        SW_Q_LANE_BASE + 1,
        q - 1,
        StructWordLin::zero().with_term(StructWordTerm::shifted(SW_W_QIDX as u32, ShiftOp::Id, -1)),
        StructWordLin::same(SW_W_QCARRY as u32),
        StructWordLin::zero().with_term(StructWordTerm::same(SW_W_QCARRY as u32, ShiftOp::Srl(1))),
    );
    w_reg.push_xor(
        SW_Q_LANE_BASE + 1,
        q - 1,
        StructWordLin::same(SW_W_QIDX as u32)
            .with_term(StructWordTerm::shifted(SW_W_QIDX as u32, ShiftOp::Id, -1))
            .with_term(StructWordTerm::same(SW_W_QCARRY as u32, ShiftOp::Id)),
    );
    w_reg.push_xor(
        SW_Q_LANE_BASE,
        q,
        StructWordLin::same(SW_W_FIB_ADDR as u32)
            .with_term(StructWordTerm::same(SW_W_QIDX as u32, ShiftOp::Sll(4)))
            .with_term(StructWordTerm::same(SW_W_OFF1 as u32, ShiftOp::Id)),
    );
    w_reg.push_xor(
        SW_Q_LANE_BASE,
        q,
        StructWordLin::same(SW_W_TW0_BASE as u32).with_term(StructWordTerm::same(SW_W_POS0 as u32, ShiftOp::Sll(6))),
    );
    // Pin `bshout_ind[0..STEP_Q] >> (2 * STEP_BSHOUT_LOG_K) == W_FIB_ADDR` in 1 single `CrossSegMask` row!
    w_reg.push_cross_and(
        SW_Q_LANE_BASE,
        q,
        StructWordLin::from_const(u64::MAX),
        CrossSegMask {
            seg: segs.bshout_ind,
            lane_vars: STEP_BSHOUT_LOG_N,
            word_vars: 0,
            word_idx: 0,
            lane_base: 0,
            op: ShiftOp::Srl((2 * STEP_BSHOUT_LOG_K) as u8),
        },
        0,
        StructWordLin::same(SW_W_FIB_ADDR as u32),
    );
    // Shifted `pos0 << (63 - b)` (`b in 0..4`) so `SW_TW_LANE_BASE` extracts `mask_b` via `Sar(63)` with ZERO `b_cross`!
    for b in 0..4usize {
        w_reg.push_xor(
            SW_Q_LANE_BASE,
            q,
            StructWordLin::same((SW_W_POS0_SH + b) as u32)
                .with_term(StructWordTerm::same(SW_W_POS0 as u32, ShiftOp::Sll((63 - b) as u8))),
        );
    }

    // 1b. Contiguous 6-stage `64x64` bit-transpose (`5` limbs in parallel, `90` rows).
    let tr_masks: [u64; 6] = [
        0x0000_0000_FFFF_FFFF,
        0x0000_FFFF_0000_FFFF,
        0x00FF_00FF_00FF_00FF,
        0x0F0F_0F0F_0F0F_0F0F,
        0x3333_3333_3333_3333,
        0x5555_5555_5555_5555,
    ];
    let tr_shifts: [u8; 6] = [32, 16, 8, 4, 2, 1];
    for s in 0..6usize {
        let in_base = SW_TRANSPOSE_BASE + s * 64;
        let out_base = in_base + 64;
        let ch_off = (out_base as i32) - 2 * (in_base as i32);
        let sh = tr_shifts[s];
        let mk = tr_masks[s];
        for limb in 0..5u32 {
            let w_val = 18 + limb;
            let w_tmp = 23 + limb;
            w_reg.push_and(
                in_base,
                32,
                StructWordLin::zero()
                    .with_term(StructWordTerm::same(w_val, ShiftOp::Srl(sh)))
                    .with_term(StructWordTerm::shifted(w_val, ShiftOp::Id, 32)),
                StructWordLin::from_const(mk),
                StructWordLin::same(w_tmp),
            );
            w_reg.push_xor(
                in_base,
                32,
                StructWordLin::zero()
                    .with_term(StructWordTerm::child(w_val, ShiftOp::Id, ch_off))
                    .with_term(StructWordTerm::same(w_val, ShiftOp::Id))
                    .with_term(StructWordTerm::same(w_tmp, ShiftOp::Sll(sh))),
            );
            w_reg.push_xor(
                in_base,
                32,
                StructWordLin::zero()
                    .with_term(StructWordTerm::child(w_val, ShiftOp::Id, ch_off + 1))
                    .with_term(StructWordTerm::shifted(w_val, ShiftOp::Id, 32))
                    .with_term(StructWordTerm::same(w_tmp, ShiftOp::Id)),
            );
        }
    }

    // 1c. Stage 0 & Stage 1 BaseFold twiddles (`SW_TW_LANE_BASE = 648`, `200` lanes, `12` rows, ZERO `b_cross`!).
    let d_q = -(SW_TW_LANE_BASE as i32);
    for sub in 0..8usize {
        w_reg.push_xor(
            SW_TW_LANE_BASE,
            q,
            StructWordLin::same((SW_W_TW0_SUB + sub) as u32)
                .with_term(StructWordTerm::shifted(SW_W_TW0_BASE as u32, ShiftOp::Id, d_q))
                .with_const((sub as u64) << 3),
        );
    }
    let basis5 = subs.step_basis(5);
    for b in 0..3usize {
        w_reg.push_and(
            SW_TW_LANE_BASE,
            q,
            StructWordLin::from_const(basis5[b].0),
            StructWordLin::zero().with_term(StructWordTerm::shifted((SW_W_POS0_SH + b) as u32, ShiftOp::Sar(63), d_q)),
            StructWordLin::same((SW_W_TW5_T0 + b) as u32),
        );
    }
    w_reg.push_and(
        SW_TW_LANE_BASE,
        q,
        StructWordLin::from_const(basis5[3].0),
        StructWordLin::zero().with_term(StructWordTerm::shifted((SW_W_POS0_SH + 3) as u32, ShiftOp::Sar(63), d_q)),
        StructWordLin::same(SW_W_TW5_ALIGNED as u32)
            .with_term(StructWordTerm::same(SW_W_TW5_POS0 as u32, ShiftOp::Id))
            .with_term(StructWordTerm::same(SW_W_TW5_T0 as u32, ShiftOp::Id))
            .with_term(StructWordTerm::same(SW_W_TW5_T1 as u32, ShiftOp::Id))
            .with_term(StructWordTerm::same(SW_W_TW5_T2 as u32, ShiftOp::Id)),
    );
    // `L_q = b_0 + b_1 tau_0 + b_2 tau_1` (`tau = subs.step_basis(22)`, `b_i` bit `12 + i` of
    // `p = pos0 >> 4`), the coordinate the final polynomial's high coefficient is multiplied by.
    let d_l = (SW_Q_LANE_BASE as i32) - (SW_L_LANE_BASE as i32);
    for i in 0..3usize {
        w_reg.push_xor(
            SW_L_LANE_BASE,
            q,
            StructWordLin::same((SW_W_L_SH + i) as u32)
                .with_term(StructWordTerm::shifted(SW_W_POS0 as u32, ShiftOp::Sll((63 - (4 + STEP_FINAL_VARS + i)) as u8), d_l)),
        );
    }
    let tau = subs.step_basis(STEP_WORD_VARS);
    let mask_l = |i: usize| StructWordLin::zero().with_term(StructWordTerm::same((SW_W_L_SH + i) as u32, ShiftOp::Sar(63)));
    w_reg.push_and(SW_L_LANE_BASE, q, StructWordLin::from_const(1), mask_l(0), StructWordLin::same(SW_W_L_T0 as u32));
    w_reg.push_and(SW_L_LANE_BASE, q, StructWordLin::from_const(tau[0].0), mask_l(1), StructWordLin::same(SW_W_L_T1 as u32));
    w_reg.push_and(
        SW_L_LANE_BASE,
        q,
        StructWordLin::from_const(tau[1].0),
        mask_l(2),
        StructWordLin::same(SW_W_L as u32)
            .with_term(StructWordTerm::same(SW_W_L_T0 as u32, ShiftOp::Id))
            .with_term(StructWordTerm::same(SW_W_L_T1 as u32, ShiftOp::Id)),
    );

    // 1d. Control plane on `SW_CTRL_LANE (923)`: `H1` (`nz_bit`), genesis/recursive checks, PoW check, `CTRL_ZERO_WORD`.
    {
        let c = SW_CTRL_LANE;
        let d_par = (SW_PARENT_WORDS_LANE as i32) - (c as i32); // +3
        let d_self = (SW_SELF_WORDS_LANE as i32) - (c as i32); // +4
        // `CTRL_ZERO_WORD == 0`.
        w_reg.push_xor(c, 1, StructWordLin::same(CTRL_ZERO_WORD as u32));
        // `H1`: 6-stage OR-fold of `self.height` (`d_self`, word `15`) -> `CTRL_NZ_BIT`, `CTRL_NZ_MASK`, `CTRL_BASE_MASK`.
        let mut emit_or_fold = |src_lin: StructWordLin, src_shift: StructWordLin, dst_w: usize| {
            let c_lin = src_lin.xor_with(&src_shift).with_term(StructWordTerm::same(dst_w as u32, ShiftOp::Id));
            w_reg.push_and(c, 1, src_lin, src_shift, c_lin);
        };
        emit_or_fold(
            StructWordLin::zero().with_term(StructWordTerm::shifted(15, ShiftOp::Id, d_self)),
            StructWordLin::zero().with_term(StructWordTerm::shifted(15, ShiftOp::Srl(1), d_self)),
            CTRL_OR1,
        );
        for (src, sh, dst) in [
            (CTRL_OR1, 2u8, CTRL_OR2),
            (CTRL_OR2, 4, CTRL_OR4),
            (CTRL_OR4, 8, CTRL_OR8),
            (CTRL_OR8, 16, CTRL_OR16),
            (CTRL_OR16, 32, CTRL_OR32),
        ] {
            emit_or_fold(
                StructWordLin::same(src as u32),
                StructWordLin::zero().with_term(StructWordTerm::same(src as u32, ShiftOp::Srl(sh))),
                dst,
            );
        }
        w_reg.push_and(c, 1, StructWordLin::same(CTRL_OR32 as u32), StructWordLin::from_const(1), StructWordLin::same(CTRL_NZ_BIT as u32));
        w_reg.push_xor(c, 1, StructWordLin::same(CTRL_NZ_MASK as u32).with_term(StructWordTerm::same(CTRL_NZ_MASK as u32, ShiftOp::Rotr64(1))));
        w_reg.push_and(c, 1, StructWordLin::same(CTRL_NZ_MASK as u32), StructWordLin::from_const(1), StructWordLin::same(CTRL_NZ_BIT as u32));
        w_reg.push_xor(c, 1, StructWordLin::same(CTRL_BASE_MASK as u32).with_term(StructWordTerm::same(CTRL_NZ_MASK as u32, ShiftOp::Id)).with_const(u64::MAX));

        // Genesis (`base_mask`): `prev_state == self.genesis_state` and `self.total_txs == BATCH_LANES`.
        for i in 0..4usize {
            w_reg.push_and(
                c,
                1,
                StructWordLin::same(CTRL_BASE_MASK as u32),
                StructWordLin::same((CTRL_PREV_STATE + i) as u32).with_term(StructWordTerm::shifted((7 + i) as u32, ShiftOp::Id, d_self)),
                StructWordLin::zero(),
            );
        }
        w_reg.push_and(
            c,
            1,
            StructWordLin::same(CTRL_BASE_MASK as u32),
            StructWordLin::zero().with_term(StructWordTerm::shifted(16, ShiftOp::Id, d_self)).with_const(BATCH_LANES as u64),
            StructWordLin::zero(),
        );

        // Recursive (`nz_mask`): `parent.step_vk_digest == self.step_vk_digest`, `parent.genesis == self.genesis`,
        // `parent.current == prev_state`, `self.height == parent.height + 1`, `self.total_txs == parent.total_txs + 64`, PoW low 26 bits == 0!
        for i in 0..11usize {
            w_reg.push_and(
                c,
                1,
                StructWordLin::same(CTRL_NZ_MASK as u32),
                StructWordLin::zero()
                    .with_term(StructWordTerm::shifted(i as u32, ShiftOp::Id, d_par))
                    .with_term(StructWordTerm::shifted(i as u32, ShiftOp::Id, d_self)),
                StructWordLin::zero(),
            );
        }
        for i in 0..4usize {
            w_reg.push_and(
                c,
                1,
                StructWordLin::same(CTRL_NZ_MASK as u32),
                StructWordLin::same((CTRL_PREV_STATE + i) as u32).with_term(StructWordTerm::shifted((11 + i) as u32, ShiftOp::Id, d_par)),
                StructWordLin::zero(),
            );
        }
        // `self.height == parent.height + 1`.
        w_reg.push_and(c, 1, StructWordLin::same(CTRL_H_CARRY as u32), StructWordLin::from_const(1), StructWordLin::from_const(1));
        w_reg.push_and(
            c,
            1,
            StructWordLin::zero().with_term(StructWordTerm::shifted(15, ShiftOp::Id, d_par)),
            StructWordLin::same(CTRL_H_CARRY as u32),
            StructWordLin::zero().with_term(StructWordTerm::same(CTRL_H_CARRY as u32, ShiftOp::Srl(1))),
        );
        w_reg.push_and(
            c,
            1,
            StructWordLin::same(CTRL_NZ_MASK as u32),
            StructWordLin::same(CTRL_H_CARRY as u32)
                .with_term(StructWordTerm::shifted(15, ShiftOp::Id, d_par))
                .with_term(StructWordTerm::shifted(15, ShiftOp::Id, d_self)),
            StructWordLin::zero(),
        );
        // `self.total_txs == parent.total_txs + 64` (exact 64-bit `+ 64`).
        w_reg.push_and(c, 1, StructWordLin::same(CTRL_TX_CARRY as u32), StructWordLin::from_const(1), StructWordLin::from_const(1));
        w_reg.push_and(
            c,
            1,
            StructWordLin::zero().with_term(StructWordTerm::shifted(16, ShiftOp::Srl(6), d_par)),
            StructWordLin::same(CTRL_TX_CARRY as u32),
            StructWordLin::zero().with_term(StructWordTerm::same(CTRL_TX_CARRY as u32, ShiftOp::Srl(1))),
        );
        w_reg.push_and(
            c,
            1,
            StructWordLin::same(CTRL_NZ_MASK as u32),
            StructWordLin::same(CTRL_TX_CARRY as u32)
                .with_term(StructWordTerm::shifted(16, ShiftOp::Srl(6), d_par))
                .with_term(StructWordTerm::shifted(16, ShiftOp::Srl(6), d_self)),
            StructWordLin::zero(),
        );
        w_reg.push_and(
            c,
            1,
            StructWordLin::same(CTRL_NZ_MASK as u32),
            StructWordLin::zero()
                .with_term(StructWordTerm::shifted(16, ShiftOp::Sll(58), d_par))
                .with_term(StructWordTerm::shifted(16, ShiftOp::Sll(58), d_self)),
            StructWordLin::zero(),
        );
        // Pre-query PoW check: low `STEP_POW_BITS = 26` bits of `CTRL_POW_SQZ` == 0 when `nz_mask == !0`.
        w_reg.push_and(
            c,
            1,
            StructWordLin::same(CTRL_NZ_MASK as u32),
            StructWordLin::zero().with_term(StructWordTerm::same(CTRL_POW_SQZ as u32, ShiftOp::Sll((64 - STEP_POW_BITS) as u8))),
            StructWordLin::zero(),
        );
    }

    // 1e. `P_VK` input packing on `SW_PVK_IN_LANE (924)` from `SW_DIGESTS_LANE (925)` (`spec_digest_wit[0..7]` + `prog_digest[7..14]`).
    {
        let l = SW_PVK_IN_LANE;
        for w in 0..6u32 {
            w_reg.push_xor(l, 1, StructWordLin::same(w).with_term(StructWordTerm::shifted(w, ShiftOp::Id, 1)));
        }
        w_reg.push_xor(l, 1, StructWordLin::zero().with_term(StructWordTerm::shifted(6, ShiftOp::Srl(16), 1)));
        w_reg.push_xor(
            l,
            1,
            StructWordLin::same(6)
                .with_term(StructWordTerm::shifted(6, ShiftOp::Id, 1))
                .with_term(StructWordTerm::shifted(7, ShiftOp::Sll(16), 1)),
        );
        for k in 0..5u32 {
            w_reg.push_xor(
                l,
                1,
                StructWordLin::same(7 + k)
                    .with_term(StructWordTerm::shifted(7 + k, ShiftOp::Srl(48), 1))
                    .with_term(StructWordTerm::shifted(8 + k, ShiftOp::Sll(16), 1)),
            );
        }
        w_reg.push_xor(
            l,
            1,
            StructWordLin::same(12)
                .with_term(StructWordTerm::shifted(12, ShiftOp::Srl(48), 1))
                .with_term(StructWordTerm::shifted(13, ShiftOp::Sll(16), 1))
                .with_const((DOMAIN_NODE as u64) << 32),
        );
    }

    // 1f. Masked word-6 checks for the 4 50-byte Keccak digest outputs (`Canopy01[2]`, `Canopy01[3]`, `P_PROG`, `P_VK`)!
    {
        let out_lane_base = STEP_KECCAK_INSTANCES;
        let push_w6_pin = |reg: &mut StructWordRegion, dst_lane: usize, dst_w: u32, perm: usize| {
            reg.push_cross_and(
                dst_lane,
                1,
                StructWordLin::from_const(0xFFFF),
                CrossSegMask { seg: segs.keccak, lane_vars: keccak_lane_vars, word_vars: 5, word_idx: 6, lane_base: out_lane_base + perm, op: ShiftOp::Id },
                0,
                StructWordLin::same(dst_w),
            );
        };
        push_w6_pin(&mut w_reg, SW_DIGESTS_LANE, 13, kp.k_prog + kp.n_prog - 1); // `prog_digest[6]`
        push_w6_pin(&mut w_reg, SW_ROOTS_LANE, 6, kp.k_canopy01 + 2); // `parent_root0[6]`
        push_w6_pin(&mut w_reg, SW_ROOTS_LANE, 13, kp.k_canopy01 + 3); // `parent_inner_root0[6]`
        push_w6_pin(&mut w_reg, SW_SELF_WORDS_LANE, 6, kp.k_p_vk); // `self.step_vk_digest[6]`
    }

    // 1g. Exact byte-packing of `SW_PARENT_BYTES_LANE` from `SW_PARENT_WORDS_LANE` (`18` rows).
    {
        let l = SW_PARENT_BYTES_LANE;
        for w in 0..6u32 {
            w_reg.push_xor(l, 1, StructWordLin::same(w).with_term(StructWordTerm::shifted(w, ShiftOp::Id, -2)));
        }
        w_reg.push_xor(l, 1, StructWordLin::zero().with_term(StructWordTerm::shifted(6, ShiftOp::Srl(16), -2)));
        w_reg.push_xor(
            l,
            1,
            StructWordLin::same(6)
                .with_term(StructWordTerm::shifted(6, ShiftOp::Id, -2))
                .with_term(StructWordTerm::shifted(7, ShiftOp::Sll(16), -2)),
        );
        for k in 7..16u32 {
            w_reg.push_xor(
                l,
                1,
                StructWordLin::same(k)
                    .with_term(StructWordTerm::shifted(k, ShiftOp::Srl(48), -2))
                    .with_term(StructWordTerm::shifted(k + 1, ShiftOp::Sll(16), -2)),
            );
        }
        w_reg.push_xor(l, 1, StructWordLin::same(16).with_term(StructWordTerm::shifted(16, ShiftOp::Srl(48), -2)));
    }
    assert!(w_reg.rows.len() <= 256, "words rows exceeded 256: {}", w_reg.rows.len());

    // --------------------------------------------------------------------------------------------
    // Region 2: `wf_reg` (co-resident on `segs.words`, `lane_vars = 15`, `word_vars = 1`, `row_vars = 3`)
    //           6-row `Shift` chain (`word 0 = pos_cur`, `word 1 = mask`)!
    // --------------------------------------------------------------------------------------------
    let mut wf_reg = StructWordRegion::new(segs.words, 15, 1);
    wf_reg.min_row_vars = 3;
    // Row 0 (`WF_PAIR_BASE .. +Q`, 256-aligned): `pos == SW_W_POS0`.
    wf_reg.push_cross_and(
        WF_PAIR_BASE,
        q,
        StructWordLin::from_const(u64::MAX),
        CrossSegMask { seg: segs.words, lane_vars: 11, word_vars: 5, word_idx: SW_W_POS0 as u32, lane_base: SW_Q_LANE_BASE, op: ShiftOp::Id },
        0,
        StructWordLin::same(0),
    );
    // Row 1 (`WF_PAIR_BASE + Q .. +2*Q`): `pos == SW_W_POS1`.
    wf_reg.push_cross_and(
        WF_PAIR_BASE + q,
        q,
        StructWordLin::from_const(u64::MAX),
        CrossSegMask { seg: segs.words, lane_vars: 11, word_vars: 5, word_idx: SW_W_POS1 as u32, lane_base: SW_Q_LANE_BASE, op: ShiftOp::Id },
        0,
        StructWordLin::same(0),
    );
    // Row 2 (`WF_PAIR_BASE + 2*Q .. +m_interleaved_mux*Q`): interleaved `m0[1..=7]` / `m1[1..7]`, `pos[i] == pos[i - 2*Q] >> 1`.
    wf_reg.push_xor(
        WF_PAIR_BASE + 2 * q,
        (m_interleaved_mux - 2) * q,
        StructWordLin::same(0).with_term(StructWordTerm::shifted(0, ShiftOp::Srl(1), -(2 * q as i32))),
    );
    // Row 3 (`WF_PAIR_BASE + m_interleaved_mux*Q .. +m_tot*Q`): `m0[8..11]`, `pos[i] == pos[i - Q] >> 1`.
    wf_reg.push_xor(
        WF_PAIR_BASE + m_interleaved_mux * q,
        m_tail_mux * q,
        StructWordLin::same(0).with_term(StructWordTerm::shifted(0, ShiftOp::Srl(1), -(q as i32))),
    );
    // Row 4 (`WF_PAIR_BASE .. +m_tot*Q`): `mask ^ Rotr64(1)(mask) == 0` -> `mask in {0, u64::MAX}`.
    wf_reg.push_xor(
        WF_PAIR_BASE,
        m_tot * q,
        StructWordLin::same(1).with_term(StructWordTerm::same(1, ShiftOp::Rotr64(1))),
    );
    // Row 5 (`WF_PAIR_BASE .. +m_tot*Q`): `(pos & 1) == (mask >> 63)`.
    wf_reg.push_and(
        WF_PAIR_BASE,
        m_tot * q,
        StructWordLin::same(0),
        StructWordLin::from_const(1),
        StructWordLin::zero().with_term(StructWordTerm::same(1, ShiftOp::Srl(63))),
    );
    assert!(wf_reg.rows.len() <= 8);

    // --------------------------------------------------------------------------------------------
    // Region 3: `cq_reg` (16-packed slots `0..16` in `canopy_q`, `lane_vars = 8`, `word_vars = 5`, `row_vars = 5`)
    // --------------------------------------------------------------------------------------------
    let cq_addr_shift = (4 * STEP_CANOPY_D) as u8; // 36 (`addr_col` starts at bit `64 + 4*d`!)
    let mut cq_reg = StructWordRegion::new(segs.canopy_q, 8, 5);
    cq_reg.min_row_vars = 5;
    // Slots `0..5`: planar `CW[pos1]` limbs (`active_start = 0`, `lane_base = 0` -> 0 carry DP, grouped into 1 cross_group!).
    for limb in 0..5usize {
        cq_reg.push_cross_and(
            0,
            q,
            StructWordLin::from_const(u64::MAX),
            CrossSegMask { seg: segs.words, lane_vars: 11, word_vars: 5, word_idx: SW_W_POS1 as u32, lane_base: 0, op: ShiftOp::Id },
            0,
            StructWordLin::zero()
                .with_term(StructWordTerm::same((2 * limb + 1) as u32, ShiftOp::Srl(cq_addr_shift)))
                .with_const((limb as u64) << STEP_D_FINAL),
        );
    }
    // Slots `5..12`: Stage 0 Canopy words `0..7` (`w in 0..7`) + masked word-6 check (`slot 11`, `word 22`).
    for w in 0..7usize {
        let s = 5 + w;
        cq_reg.push_cross_and(
            0,
            q,
            StructWordLin::from_const(u64::MAX),
            CrossSegMask { seg: segs.words, lane_vars: 11, word_vars: 5, word_idx: SW_W_TOP0 as u32, lane_base: 0, op: ShiftOp::Sll(3) },
            0,
            StructWordLin::zero()
                .with_term(StructWordTerm::same((2 * s + 1) as u32, ShiftOp::Srl(cq_addr_shift)))
                .with_const((CANOPY0_ARENA_BASE + w) as u64),
        );
    }
    cq_reg.push_cross_and(
        0,
        q,
        StructWordLin::from_const(0xFFFF),
        CrossSegMask {
            seg: segs.keccak,
            lane_vars: keccak_lane_vars,
            word_vars: 5,
            word_idx: 6,
            lane_base: STEP_KECCAK_INSTANCES + kp.m0_perm(STEP_MERKLE0_LEVELS - 1, 0),
            op: ShiftOp::Id,
        },
        0,
        StructWordLin::same(2 * (5 + 6)),
    );
    // Slots `12..16`: Stage 1 Canopy words `0..4`.
    for w in 0..4usize {
        let s = 12 + w;
        cq_reg.push_cross_and(
            0,
            q,
            StructWordLin::from_const(u64::MAX),
            CrossSegMask { seg: segs.words, lane_vars: 11, word_vars: 5, word_idx: SW_W_TOP1 as u32, lane_base: 0, op: ShiftOp::Sll(3) },
            0,
            StructWordLin::zero()
                .with_term(StructWordTerm::same((2 * s + 1) as u32, ShiftOp::Srl(cq_addr_shift)))
                .with_const((CANOPY1_ARENA_BASE + w) as u64),
        );
    }
    assert!(cq_reg.rows.len() <= 32);

    // --------------------------------------------------------------------------------------------
    // Region 4: `cq_tail_reg` (`256`-aligned 3-slot tail for Stage 1 Canopy words `4, 5, 6`, `lane_vars = 12`, `word_vars = 1`)
    // --------------------------------------------------------------------------------------------
    let mut cq_tail_reg = StructWordRegion::new(segs.canopy_q, 12, 1);
    cq_tail_reg.min_row_vars = 2;
    for (idx, &q_base) in CANOPY_Q_TAIL_BASES.iter().enumerate() {
        let w = 4 + idx;
        cq_tail_reg.push_cross_and(
            q_base,
            q,
            StructWordLin::from_const(u64::MAX),
            CrossSegMask { seg: segs.words, lane_vars: 11, word_vars: 5, word_idx: SW_W_TOP1 as u32, lane_base: 0, op: ShiftOp::Sll(3) },
            0,
            StructWordLin::zero()
                .with_term(StructWordTerm::same(1, ShiftOp::Srl(cq_addr_shift)))
                .with_const((CANOPY1_ARENA_BASE + w) as u64),
        );
    }
    cq_tail_reg.push_cross_and(
        CANOPY_Q_TAIL_BASES[2],
        q,
        StructWordLin::from_const(0xFFFF),
        CrossSegMask {
            seg: segs.keccak,
            lane_vars: keccak_lane_vars,
            word_vars: 5,
            word_idx: 6,
            lane_base: STEP_KECCAK_INSTANCES + kp.m1_perm(STEP_MERKLE1_LEVELS - 1, 0),
            op: ShiftOp::Id,
        },
        0,
        StructWordLin::same(0),
    );
    assert!(cq_tail_reg.rows.len() <= 4);

    // --------------------------------------------------------------------------------------------
    // Region 5: `bshout_ind` (`lane_vars = STEP_BSHOUT_LOG_N - 2`, `word_vars = 2`, `row_vars = 4`) — binds 4-packed `P_w` (`H2`!)
    // --------------------------------------------------------------------------------------------
    let mut bi_reg = StructWordRegion::new(segs.bshout_ind, STEP_BSHOUT_LOG_N - 2, 2);
    bi_reg.min_row_vars = 4;
    let start_blk = STEP_BSHOUT_DYN_END / 4; // 52
    let addr_mask = (1u64 << STEP_BSHOUT_LOG_K) - 1; // 0xFFFF
    let bs_addr_sh = (2 * STEP_BSHOUT_LOG_K) as u8; // 32
    let bs_hi_sh = (3 * STEP_BSHOUT_LOG_K) as u8; // 48
    for r in 0..4usize {
        bi_reg.push_cross_and(
            start_blk,
            pw_lanes,
            StructWordLin::from_const(addr_mask),
            CrossSegMask {
                seg: segs.canopy,
                lane_vars: 18,
                word_vars: 0,
                word_idx: 0,
                lane_base: CANOPY_PROG_BASE + const_bytes_words,
                op: if r == 0 { ShiftOp::Id } else { ShiftOp::Srl((16 * r) as u8) },
            },
            0,
            StructWordLin::zero().with_term(StructWordTerm::same(r as u32, ShiftOp::Srl(bs_addr_sh))),
        );
        // Zero bits `3*log_k..64` so `Srl(2*log_k)` isolates the exact `log_k`-bit address!
        bi_reg.push_xor(start_blk, pw_lanes, StructWordLin::zero().with_term(StructWordTerm::same(r as u32, ShiftOp::Srl(bs_hi_sh))));
    }
    assert!(bi_reg.rows.len() <= 16);

    vec![k_reg, w_reg, wf_reg, cq_reg, cq_tail_reg, bi_reg]
}

/// Build the 9 [`RowBinExtRegion`]s (`fold0`, `alg_main`, `alg_aux`, `keccak_gkr`, `keccak_gkr_vm`,
/// `canopy_vm`, `alg_vm1`, `alg_vm2`, `alg_vm3`).
fn build_binext_regions(
    segs: &StepSegs,
    slots: &ParentSlots,
    gadgets: &StepGadgets,
    geom: &EvalVmGeometry,
    subs: &Subspaces,
    g0_invs: &[GF2_64],
) -> Vec<RowBinExtRegion> {
    let sc = &slots.sc;

    // 0. `fold0` (`lane_vars = 12`, `slot_vars = 3`, `packed_gf64 = 0b11`).
    let mut r_fold0 = RowBinExtRegion::new(segs.fold0, 12, 3);
    r_fold0.packed_gf64_slots = (1 << 0) | (1 << 1);
    r_fold0.min_row_vars = 6;
    gadgets.layer0.emit_rows(&mut r_fold0, subs, g0_invs);
    geom.emit_rows_for_region(&mut r_fold0);
    assert!(r_fold0.rows.len() <= 64, "fold0 rows: {}", r_fold0.rows.len());

    // 1. `alg_main` (`lane_vars = 13`, `slot_vars = 3`, `min_row_vars = 8` — 5 collapsed sumcheck blocks = 17 rows!).
    let mut r_main = RowBinExtRegion::new(segs.alg_main, 13, 3);
    r_main.min_row_vars = 8;
    gadgets.layer1.emit_rows(&mut r_main, subs, g0_invs);

    // Collapse ALL 46 parent sumcheck chains into 5 contiguous single-block emissions (`17` rows total)!
    emit_sumcheck_deg2_rows(&mut r_main, sc.deg2_start, sc.deg2_end - 1 - sc.deg2_start);
    emit_sumcheck_deg2_lagrange_rows(&mut r_main, sc.deg2_lag_start, sc.deg2_lag_end - 1 - sc.deg2_lag_start);
    emit_sumcheck_gruen_rows(&mut r_main, sc.gruen_start, sc.gruen_end - 1 - sc.gruen_start);
    emit_sumcheck_deg3_rows(&mut r_main, sc.deg3_start, sc.deg3_end - 1 - sc.deg3_start);
    emit_sumcheck_deg4_monomial_rows(
        &mut r_main,
        sc.deg4_start,
        sc.deg4_end - 1 - sc.deg4_start,
        slots.r4fft_t3_slot7_base,
    );

    // `Z_POW[0..136]` in `slot 6` of `z_pow_lane_start .. +136`: `Z_POW[0] == 1`, `Z_POW[p] == Z_POW[p-1] * zeta`!
    let zeta_l = (slots.uni_tr_zeta as usize) >> 3;
    let zeta_s = (slots.uni_tr_zeta as usize) & 7;
    let zeta_ref = RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(zeta_s as u32, 0, zeta_l as u32));
    r_main.push_lin(slots.z_pow_lane_start, 1, RowBinExtLin::same(6).with_const(BinExt::ONE));
    r_main.push_mul(
        slots.z_pow_lane_start + 1,
        135,
        RowBinExtLin::zero().with_term(RowBinExtTerm::shifted(6, 0, -1)),
        zeta_ref,
        RowBinExtLin::same(6),
    );

    // Pin limbs `1..5 == 0` on `nz_bit` AND on all `17` `parent_stmt_ext` `GF2_64`-embedded slots!
    r_main.push_lin(
        slots.nz_bit_lane,
        1,
        RowBinExtLin::same(slots.nz_bit_slot as u32).with_term(RowBinExtTerm::same_gf64(slots.nz_bit_slot as u32, 0)),
    );
    r_main.push_lin(
        slots.parent_stmt_ext_lane_start,
        STEP_STMT_WORDS,
        RowBinExtLin::same(7).with_term(RowBinExtTerm::same_gf64(7, 0)),
    );

    // Four zero-VM-op `EqTreeLayout`s (`r_outer[0..9]`, `uni_rho[9..18]`, `r_outer[6..14]`, `uni_rho[11..17]`).
    slots.eq_be_ri.emit_rows(&mut r_main);
    slots.eq_kg_slot.emit_rows(&mut r_main);
    slots.eq_word_ri.emit_rows(&mut r_main);
    slots.eq_rho_kl_lo.emit_rows(&mut r_main);

    geom.emit_rows_for_region(&mut r_main);
    assert!(r_main.rows.len() <= 256, "alg_main rows exceeded 256: {}", r_main.rows.len());

    // 2. `alg_aux` (`lane_vars = 12`, `slot_vars = 3`, `min_row_vars = 8`).
    let mut r_aux = RowBinExtRegion::new(segs.alg_aux, 12, 3);
    r_aux.min_row_vars = 8;
    gadgets.final_mle.emit_rows(&mut r_aux);
    gadgets.bshout_prod.emit_rows(&mut r_aux);
    gadgets.canopy_prod.emit_rows(&mut r_aux);
    gadgets.ring_frob.emit_rows(&mut r_aux);
    gadgets.sigma.emit_rows(&mut r_aux);
    geom.emit_rows_for_region(&mut r_aux);
    assert!(r_aux.rows.len() <= 256, "alg_aux rows exceeded 256: {}", r_aux.rows.len());

    // 3. `keccak_gkr` (`KeccakGkrCompactLayout`: `lane_vars = 4`, `slot_vars = 9`, lanes `0..12`, `406` rows).
    let mut r_kg = RowBinExtRegion::new(segs.keccak_gkr, KeccakGkrCompactLayout::LANE_VARS, KeccakGkrCompactLayout::SLOT_VARS);
    r_kg.min_row_vars = 9;
    r_kg.tail_lane_start = 0;
    r_kg.tail_lane_end = KECCAK_GKR_LAYERS;
    gadgets.keccak_gkr.emit_rows(&mut r_kg);
    assert!(r_kg.rows.len() <= 512, "keccak_gkr rows exceeded 512: {}", r_kg.rows.len());

    // 4. `keccak_gkr_vm` (co-resident external VM tail on `segs.keccak_gkr`: lanes `768..1024`).
    let mut r_kg_vm = RowBinExtRegion::new(segs.keccak_gkr, 10, 3);
    r_kg_vm.min_row_vars = 3;
    r_kg_vm.tail_lane_start = KG_VM_BASE_LANE;
    r_kg_vm.tail_lane_end = 1024;
    geom.emit_rows_for_region(&mut r_kg_vm);
    assert!(r_kg_vm.rows.len() <= 8, "keccak_gkr_vm rows: {}", r_kg_vm.rows.len());

    // 5. `canopy_vm` (co-resident external VM tail on `segs.canopy`: lanes `3072..4096`).
    let mut r_can_vm = RowBinExtRegion::new(segs.canopy, 12, 3);
    r_can_vm.min_row_vars = 3;
    r_can_vm.tail_lane_start = CANOPY_VM_BASE_LANE;
    r_can_vm.tail_lane_end = 4096;
    geom.emit_rows_for_region(&mut r_can_vm);
    assert!(r_can_vm.rows.len() <= 8, "canopy_vm rows: {}", r_can_vm.rows.len());

    // 6..8. `alg_vm1..3`.
    let mut r_vm1 = RowBinExtRegion::new(segs.alg_vm1, 13, 3);
    r_vm1.min_row_vars = 2;
    geom.emit_rows_for_region(&mut r_vm1);
    assert!(r_vm1.rows.len() <= 4, "alg_vm1 rows: {}", r_vm1.rows.len());

    let mut r_vm2 = RowBinExtRegion::new(segs.alg_vm2, 12, 3);
    r_vm2.min_row_vars = 3;
    geom.emit_rows_for_region(&mut r_vm2);
    assert!(r_vm2.rows.len() <= 8, "alg_vm2 rows: {}", r_vm2.rows.len());

    let mut r_vm3 = RowBinExtRegion::new(segs.alg_vm3, 12, 3);
    r_vm3.min_row_vars = 4;
    geom.emit_rows_for_region(&mut r_vm3);
    assert!(r_vm3.rows.len() <= 16, "alg_vm3 rows: {}", r_vm3.rows.len());

    vec![r_fold0, r_main, r_aux, r_kg, r_kg_vm, r_can_vm, r_vm1, r_vm2, r_vm3]
}

/// Build ALL `LinkRangeRule`s and `LinkTripleRule`s wiring every segment and gadget together
/// (squeezed transcript words are bound directly by `SqueezeCheckSpec`!).
#[allow(clippy::too_many_arguments)]
fn build_links(
    segs: &StepSegs,
    slots: &ParentSlots,
    gadgets: &StepGadgets,
    geom: &EvalVmGeometry,
    kp: &KeccakPlan,
    const_bytes_words: usize,
    pw_words: usize,
) -> (Vec<LinkRangeRule>, Vec<LinkTripleRule>) {
    let mut lr = Vec::new();
    let mut lt = Vec::new();
    let q = STEP_Q;
    let sc = &slots.sc;
    let k_out_base = STEP_KECCAK_INSTANCES * 32;

    let slot_word = |s: SlotId| -> usize { (s as usize) * 8 };
    let loc_word = |lane: usize, slot: usize| -> usize { ((lane << 3) | slot) * 8 };
    let ext_pairs = |src_s: usize, dst_s: usize| -> Vec<(usize, usize)> {
        (0..5usize).map(|k| (src_s * 8 + k, dst_s * 8 + k)).collect()
    };
    let link_ext = |out: &mut Vec<LinkRangeRule>, s_seg: SegId, s_lane: usize, s_slot: usize, d_seg: SegId, d_lane: usize, d_slot: usize| {
        out.push(LinkRangeRule {
            src_seg: s_seg,
            src_word_base: loc_word(s_lane, s_slot),
            src_stride_log: 0,
            dst_seg: d_seg,
            dst_word_base: loc_word(d_lane, d_slot),
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..5).map(|k| (k, k)).collect(),
        });
    };

    // 1. `EvalVm` external bank output mirrors (`KeccakGkrCompactLayout` has ZERO internal links!).
    geom.emit_mirror_links(&mut lr);

    // 2. The 400-bit `Digest50` receipt chain. `S_BATCH` block `l` is one 64-word receipt under
    //    the Lean-emitted slot circuit; `keccak` permutations `(k_rcpt_b0 + l, k_rcpt_b1 + l,
    //    k_rcpt_b2 + l)` absorb the 320-byte message across 3 RFC 9861 `TurboSHAKE256` blocks
    //    (`In_0[0..4]` root before, `In_0[4..11]` 7-limb nullifier, `In_0[11..16]` asset/amounts/
    //    era/net_next, `Out_2[0..4]` root after).
    let rcpt_b0_in = kp.k_rcpt_b0 * 32;
    let rcpt_b0_out = k_out_base + kp.k_rcpt_b0 * 32;
    let rcpt_b1_in = kp.k_rcpt_b1 * 32;
    let rcpt_b1_out = k_out_base + kp.k_rcpt_b1 * 32;
    let rcpt_b2_in = kp.k_rcpt_b2 * 32;
    let rcpt_b2_out = k_out_base + kp.k_rcpt_b2 * 32;
    let prev_b0_in = kp.k_rcpt_prev_b0() * 32;
    let prev_b2_out = k_out_base + kp.k_rcpt_prev_b2() * 32;
    let genesis_b0_in = kp.k_rcpt_genesis_b0() * 32;
    let genesis_b2_out = k_out_base + kp.k_rcpt_genesis_b2() * 32;
    //    2a. The receipt words the slot circuit constrains (including all 7 nullifier limbs) are
    //        the exact words absorbed in Block 0.
    {
        let mut pairs: Vec<(usize, usize)> = (0..7).map(|j| (SLOT_NULLIFIER + j, ABSORB_NULLIFIER + j)).collect();
        pairs.extend_from_slice(&[
            (SLOT_ASSET, ABSORB_ASSET),
            (SLOT_AMT_IN, ABSORB_AMT_IN),
            (SLOT_AMT_OUT, ABSORB_AMT_OUT),
            (SLOT_ERA, ABSORB_ERA),
            (SLOT_NET_NEXT, ABSORB_NET_NEXT),
        ]);
        lr.push(LinkRangeRule {
            src_seg: segs.batch,
            src_word_base: 0,
            src_stride_log: 6,
            dst_seg: segs.keccak,
            dst_word_base: rcpt_b0_in,
            dst_stride_log: 5,
            count: BATCH_LANES,
            word_pairs: pairs,
        });
    }
    //    2b. Each block starts from the previous one: all 7 nullifier limbs, balance, anchor era, asset.
    {
        let mut pairs: Vec<(usize, usize)> = (0..7).map(|j| (SLOT_NULLIFIER + j, SLOT_NULLIFIER_PREV + j)).collect();
        pairs.extend_from_slice(&[
            (SLOT_NET_NEXT, SLOT_NET),
            (SLOT_ANCHOR_ERA, SLOT_ANCHOR_ERA),
            (SLOT_ASSET, SLOT_ASSET),
        ]);
        lr.push(LinkRangeRule {
            src_seg: segs.batch,
            src_word_base: 0,
            src_stride_log: 6,
            dst_seg: segs.batch,
            dst_word_base: 64,
            dst_stride_log: 6,
            count: BATCH_LANES - 1,
            word_pairs: pairs,
        });
    }
    //    2c. Root chaining: `prev_state` -> `b0[0]`, `b2_out[l]` -> `b0_in[l + 1]`, `b2_out[63]`
    //        -> `self.current_state`.
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_CTRL_LANE * 32 + CTRL_PREV_STATE,
        src_stride_log: 0,
        dst_seg: segs.keccak,
        dst_word_base: rcpt_b0_in,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..4).map(|i| (i, i)).collect(),
    });
    lr.push(LinkRangeRule {
        src_seg: segs.keccak,
        src_word_base: rcpt_b2_out,
        src_stride_log: 5,
        dst_seg: segs.keccak,
        dst_word_base: rcpt_b0_in + 32,
        dst_stride_log: 5,
        count: BATCH_LANES - 1,
        word_pairs: (0..4).map(|i| (i, i)).collect(),
    });
    lr.push(LinkRangeRule {
        src_seg: segs.keccak,
        src_word_base: rcpt_b2_out + (BATCH_LANES - 1) * 32,
        src_stride_log: 0,
        dst_seg: segs.words,
        dst_word_base: SW_SELF_WORDS_LANE * 32 + 11,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..4).map(|i| (i, i)).collect(),
    });
    //    2d. `prev_state` is re-hashed across 3 blocks, giving block `0` the chain's last 400-bit
    //        nullifier (7 limbs) and balance.
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_CTRL_LANE * 32 + CTRL_PREV_STATE,
        src_stride_log: 0,
        dst_seg: segs.keccak,
        dst_word_base: prev_b2_out,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..4).map(|i| (i, i)).collect(),
    });
    {
        let mut pairs: Vec<(usize, usize)> = (0..7).map(|j| (ABSORB_NULLIFIER + j, SLOT_NULLIFIER_PREV + j)).collect();
        pairs.push((ABSORB_NET_NEXT, SLOT_NET));
        lr.push(LinkRangeRule {
            src_seg: segs.keccak,
            src_word_base: prev_b0_in,
            src_stride_log: 0,
            dst_seg: segs.batch,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: pairs,
        });
    }
    //    2e. `self.genesis_state` is re-hashed across 3 blocks, giving block `0` the chain's asset
    //        and anchor era.
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_SELF_WORDS_LANE * 32 + 7,
        src_stride_log: 0,
        dst_seg: segs.keccak,
        dst_word_base: genesis_b2_out,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..4).map(|i| (i, i)).collect(),
    });
    lr.push(LinkRangeRule {
        src_seg: segs.keccak,
        src_word_base: genesis_b0_in,
        src_stride_log: 0,
        dst_seg: segs.batch,
        dst_word_base: 0,
        dst_stride_log: 0,
        count: 1,
        word_pairs: vec![(ABSORB_ASSET, SLOT_ASSET), (ABSORB_ERA, SLOT_ANCHOR_ERA)],
    });
    //    2f. 3-block sponge capacity continuity: `Out_0[17..25] == In_1[17..25]`.
    lr.push(LinkRangeRule {
        src_seg: segs.keccak,
        src_word_base: rcpt_b0_out,
        src_stride_log: 5,
        dst_seg: segs.keccak,
        dst_word_base: rcpt_b1_in,
        dst_stride_log: 5,
        count: RECEIPT_PERMS,
        word_pairs: (17..25).map(|i| (i, i)).collect(),
    });
    //    2g. 3-block sponge unchanged rate + capacity continuity: `Out_1[7..16, 17..25] == In_2[7..16, 17..25]`.
    lr.push(LinkRangeRule {
        src_seg: segs.keccak,
        src_word_base: rcpt_b1_out,
        src_stride_log: 5,
        dst_seg: segs.keccak,
        dst_word_base: rcpt_b2_in,
        dst_stride_log: 5,
        count: RECEIPT_PERMS,
        word_pairs: (7..16).chain(17..25).map(|i| (i, i)).collect(),
    });

    // 3. `H1` `nz_bit` + `parent_stmt_ext` (`GF2_64` embedded words).
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_CTRL_LANE * 32 + CTRL_NZ_BIT,
        src_stride_log: 0,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(slots.nz_bit_lane, slots.nz_bit_slot),
        dst_stride_log: 0,
        count: 1,
        word_pairs: vec![(0, 0)],
    });
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_CTRL_LANE * 32 + CTRL_NZ_BIT,
        src_stride_log: 0,
        dst_seg: segs.keccak_gkr,
        dst_word_base: KeccakGkrCompactLayout::slot_word_off(
            KeccakGkrCompactLayout::NZ_BIT_LANE,
            KeccakGkrCompactLayout::SLOT_NZ_BIT,
        ),
        dst_stride_log: 0,
        count: 1,
        word_pairs: vec![(0, 0)],
    });
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_PARENT_WORDS_LANE * 32,
        src_stride_log: 0,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(slots.parent_stmt_ext_lane_start, 7),
        dst_stride_log: 6,
        count: STEP_STMT_WORDS,
        word_pairs: vec![(0, 0)],
    });

    // 4. `S_KECCAK` capacity chaining & unchanged pad words (moved here so `keccak` stays `<= 64` rows!).
    let zero_wp = SW_CTRL_LANE * 32 + CTRL_ZERO_WORD;
    // Absorb lane 0 cap == 0 & `P_PROG` lane 0 cap + word 16 == 0.
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: zero_wp,
        src_stride_log: 0,
        dst_seg: segs.keccak,
        dst_word_base: 0,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (17..25).map(|w| (0, w)).collect(),
    });
    if kp.t_abs > 1 {
        lr.push(LinkRangeRule {
            src_seg: segs.keccak,
            src_word_base: k_out_base,
            src_stride_log: 5,
            dst_seg: segs.keccak,
            dst_word_base: 32,
            dst_stride_log: 5,
            count: kp.t_abs - 1,
            word_pairs: (17..25).map(|w| (w, w)).collect(),
        });
    }
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: zero_wp,
        src_stride_log: 0,
        dst_seg: segs.keccak,
        dst_word_base: kp.k_prog * 32,
        dst_stride_log: 0,
        count: 1,
        word_pairs: if kp.n_prog > 1 { (16..25).map(|w| (0, w)).collect() } else { (17..25).map(|w| (0, w)).collect() },
    });
    if kp.n_prog > 1 {
        lr.push(LinkRangeRule {
            src_seg: segs.keccak,
            src_word_base: k_out_base + kp.k_prog * 32,
            src_stride_log: 5,
            dst_seg: segs.keccak,
            dst_word_base: (kp.k_prog + 1) * 32,
            dst_stride_log: 5,
            count: kp.n_prog - 1,
            word_pairs: (17..25).map(|w| (w, w)).collect(),
        });
        if kp.n_prog > 2 {
            lr.push(LinkRangeRule {
                src_seg: segs.keccak,
                src_word_base: k_out_base + kp.k_prog * 32 + 16,
                src_stride_log: 5,
                dst_seg: segs.keccak,
                dst_word_base: (kp.k_prog + 1) * 32 + 16,
                dst_stride_log: 5,
                count: kp.n_prog - 2,
                word_pairs: vec![(0, 0)],
            });
        }
    }
    // Leaf0 & Leaf1 capacity chaining + unchanged final-block rate words.
    for (prev, cur, extra_words) in [
        (kp.k_leaf0_b0, kp.k_leaf0_b1, &[][..]),
        (kp.k_leaf0_b1, kp.k_leaf0_b2, &[][..]),
        (kp.k_leaf0_b2, kp.k_leaf0_b3, &[14usize, 15][..]),
        (kp.k_leaf1_b0, kp.k_leaf1_b1, &[][..]),
        (kp.k_leaf1_b1, kp.k_leaf1_b2, &[][..]),
        (kp.k_leaf1_b2, kp.k_leaf1_b3, &[][..]),
        (kp.k_leaf1_b3, kp.k_leaf1_b4, &[13usize, 14, 15][..]),
    ] {
        let mut pairs: Vec<(usize, usize)> = extra_words.iter().map(|&w| (w, w)).collect();
        pairs.extend((17..25).map(|w| (w, w)));
        lr.push(LinkRangeRule {
            src_seg: segs.keccak,
            src_word_base: k_out_base + prev * 32,
            src_stride_log: 5,
            dst_seg: segs.keccak,
            dst_word_base: cur * 32,
            dst_stride_log: 5,
            count: q,
            word_pairs: pairs,
        });
    }
    // Canopy01[256..512] `left[0..6]` direct copy from `canopy[40960..45056]`.
    lr.push(LinkRangeRule {
        src_seg: segs.canopy,
        src_word_base: CANOPY0_ARENA_BASE,
        src_stride_log: 4,
        dst_seg: segs.keccak,
        dst_word_base: (kp.k_canopy01 + 256) * 32,
        dst_stride_log: 5,
        count: 256,
        word_pairs: (0..6).map(|w| (w, w)).collect(),
    });

    // 5. Leaf0 & Leaf1 fiber absorption into `S_KECCAK`.
    let leaf0_word = |i: usize| -> usize { (i / 8) * 64 + (i % 8) };
    lr.push(LinkRangeRule {
        src_seg: segs.fold0,
        src_word_base: 0,
        src_stride_log: 9,
        dst_seg: segs.keccak,
        dst_word_base: kp.k_leaf0_b0 * 32,
        dst_stride_log: 5,
        count: q,
        word_pairs: (0..17).map(|i| (leaf0_word(i), i)).collect(),
    });
    for (prev, cur, off, cnt_w) in [
        (kp.k_leaf0_b0, kp.k_leaf0_b1, 17usize, 17usize),
        (kp.k_leaf0_b1, kp.k_leaf0_b2, 34, 17),
        (kp.k_leaf0_b2, kp.k_leaf0_b3, 51, 13),
    ] {
        lt.push(LinkTripleRule {
            a_seg: segs.keccak,
            a_word_base: k_out_base + prev * 32,
            a_stride_log: 5,
            b_seg: segs.fold0,
            b_word_base: 0,
            b_stride_log: 9,
            c_seg: segs.keccak,
            c_word_base: cur * 32,
            c_stride_log: 5,
            count: q,
            word_triples: (0..cnt_w).map(|i| (i, leaf0_word(off + i), i)).collect(),
        });
    }
    let leaf1_word = |i: usize| -> usize {
        let ext_idx = i / 5;
        let limb = i % 5;
        (ext_idx / 8) * 64 + (ext_idx % 8) * 8 + limb
    };
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: 0,
        src_stride_log: 7,
        dst_seg: segs.keccak,
        dst_word_base: kp.k_leaf1_b0 * 32,
        dst_stride_log: 5,
        count: q,
        word_pairs: (0..17).map(|i| (leaf1_word(i), i)).collect(),
    });
    for (prev, cur, off, cnt_w) in [
        (kp.k_leaf1_b0, kp.k_leaf1_b1, 17usize, 17usize),
        (kp.k_leaf1_b1, kp.k_leaf1_b2, 34, 17),
        (kp.k_leaf1_b2, kp.k_leaf1_b3, 51, 17),
        (kp.k_leaf1_b3, kp.k_leaf1_b4, 68, 12),
    ] {
        lt.push(LinkTripleRule {
            a_seg: segs.keccak,
            a_word_base: k_out_base + prev * 32,
            a_stride_log: 5,
            b_seg: segs.alg_main,
            b_word_base: 0,
            b_stride_log: 7,
            c_seg: segs.keccak,
            c_word_base: cur * 32,
            c_stride_log: 5,
            count: q,
            word_triples: (0..cnt_w).map(|i| (i, leaf1_word(off + i), i)).collect(),
        });
    }

    // 6. `P_PROG` (`H2`!) & `P_VK` + `Canopy01[2..4]` root links (words `0..6`; word `6` masked in `words`!).
    lr.push(LinkRangeRule {
        src_seg: segs.canopy,
        src_word_base: CANOPY_PROG_BASE,
        src_stride_log: 0,
        dst_seg: segs.keccak,
        dst_word_base: kp.k_prog * 32,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..16).map(|w| (w, w)).collect(),
    });
    if kp.n_prog > 1 {
        lt.push(LinkTripleRule {
            a_seg: segs.keccak,
            a_word_base: k_out_base + kp.k_prog * 32,
            a_stride_log: 5,
            b_seg: segs.canopy,
            b_word_base: CANOPY_PROG_BASE + 16,
            b_stride_log: 4,
            c_seg: segs.keccak,
            c_word_base: (kp.k_prog + 1) * 32,
            c_stride_log: 5,
            count: kp.n_prog - 1,
            word_triples: (0..16).map(|w| (w, w, w)).collect(),
        });
    }
    // Bind `const_pool[0..192]` (`alg_main`, all 8 words/slot so words `5..8 == 0` are automatically pinned
    // by `alg_main`'s `RowBinExtRegion` tail check -> zero slack bits in `P_PROG`!) into `canopy`!
    let const_canopy_base = CANOPY_PROG_BASE + const_bytes_words + pw_words;
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: loc_word(sc.deg2_start, 5),
        src_stride_log: 6,
        dst_seg: segs.canopy,
        dst_word_base: const_canopy_base,
        dst_stride_log: 3,
        count: 128,
        word_pairs: (0..8).map(|k| (k, k)).collect(),
    });
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: loc_word(sc.deg2_start, 6),
        src_stride_log: 6,
        dst_seg: segs.canopy,
        dst_word_base: const_canopy_base + 128 * 8,
        dst_stride_log: 3,
        count: 64,
        word_pairs: (0..8).map(|k| (k, k)).collect(),
    });
    // `P_VK` input (`SW_PVK_IN_LANE[0..13]`) -> `keccak In[k_p_vk][0..13]`.
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_PVK_IN_LANE * 32,
        src_stride_log: 0,
        dst_seg: segs.keccak,
        dst_word_base: kp.k_p_vk * 32,
        dst_stride_log: 0,
        count: 1,
        word_pairs: (0..13).map(|w| (w, w)).collect(),
    });
    // Words `0..6` of `prog_digest`, `parent_root0`, `parent_inner_root0`, `self.step_vk_digest`.
    for (perm, dst_lane, dst_off) in [
        (kp.k_prog + kp.n_prog - 1, SW_DIGESTS_LANE, 7usize),
        (kp.k_canopy01 + 2, SW_ROOTS_LANE, 0),
        (kp.k_canopy01 + 3, SW_ROOTS_LANE, 7),
        (kp.k_p_vk, SW_SELF_WORDS_LANE, 0),
    ] {
        lr.push(LinkRangeRule {
            src_seg: segs.keccak,
            src_word_base: k_out_base + perm * 32,
            src_stride_log: 0,
            dst_seg: segs.words,
            dst_word_base: dst_lane * 32 + dst_off,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..6).map(|w| (w, w)).collect(),
        });
    }

    // 7. `canopy_q` values (16-packed + 3-slot tail -> 5 compact rules instead of 17!):
    //    - `CW[0..5]` (words `0, 2, 4, 6, 8` of lane `q`, stride 32) -> the layer-1 gadget's `cw` slot.
    lr.push(LinkRangeRule {
        src_seg: segs.canopy_q,
        src_word_base: 0,
        src_stride_log: 5,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(gadgets.layer1.cw_base(), 0),
        dst_stride_log: 6,
        count: q,
        word_pairs: (0..5).map(|limb| (2 * limb, limb)).collect(),
    });
    //    - `Canopy0[0..6]` (slots `5..11` -> words `10, 12, 14, 16, 18, 20`, stride 32) -> `keccak Out[m0[8]]`!
    lr.push(LinkRangeRule {
        src_seg: segs.canopy_q,
        src_word_base: 0,
        src_stride_log: 5,
        dst_seg: segs.keccak,
        dst_word_base: k_out_base + kp.m0_perm(STEP_MERKLE0_LEVELS - 1, 0) * 32,
        dst_stride_log: 5,
        count: q,
        word_pairs: (0..6).map(|w| (2 * (5 + w), w)).collect(),
    });
    //    - `Canopy1[0..4]` (slots `12..16` -> words `24, 26, 28, 30`, stride 32) -> `keccak Out[m1[4]][0..4]`!
    lr.push(LinkRangeRule {
        src_seg: segs.canopy_q,
        src_word_base: 0,
        src_stride_log: 5,
        dst_seg: segs.keccak,
        dst_word_base: k_out_base + kp.m1_perm(STEP_MERKLE1_LEVELS - 1, 0) * 32,
        dst_stride_log: 5,
        count: q,
        word_pairs: (0..4).map(|w| (2 * (12 + w), w)).collect(),
    });
    //    - `Canopy1[4, 5]` (tail queries at `CANOPY_Q_TAIL_BASES[0, 1]`, stride 2) -> `keccak Out[m1[4]][4, 5]`!
    for (idx, w) in [(0usize, 4usize), (1usize, 5usize)] {
        lr.push(LinkRangeRule {
            src_seg: segs.canopy_q,
            src_word_base: CANOPY_Q_TAIL_BASES[idx] * 2,
            src_stride_log: 1,
            dst_seg: segs.keccak,
            dst_word_base: k_out_base + kp.m1_perm(STEP_MERKLE1_LEVELS - 1, 0) * 32 + w,
            dst_stride_log: 5,
            count: q,
            word_pairs: vec![(0, 0)],
        });
    }

    // 8. Layer 0 & Layer 1 BaseFold twiddles, fold challenges, and Stage 0 -> Stage 1 fiber copy!
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_TW_LANE_BASE * 32,
        src_stride_log: 5,
        dst_seg: segs.fold0,
        dst_word_base: 0,
        dst_stride_log: 9,
        count: q,
        word_pairs: (0..8).map(|sub| (SW_W_TW0_SUB + sub, sub * 64 + 8)).collect(),
    });
    lr.push(LinkRangeRule {
        src_seg: segs.fold0,
        src_word_base: 8 + 5,
        src_stride_log: 9,
        dst_seg: segs.words,
        dst_word_base: SW_TW_LANE_BASE * 32 + SW_W_TW5_POS0,
        dst_stride_log: 5,
        count: q,
        word_pairs: vec![(0, 0)],
    });
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_TW_LANE_BASE * 32 + SW_W_TW5_ALIGNED,
        src_stride_log: 5,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(gadgets.layer1.split_tw_lane(0), 7) + 4,
        dst_stride_log: 6,
        count: q,
        word_pairs: vec![(0, 0)],
    });
    // `layer0_folded[q]` -> `alg_main` `dyn_fiber_lane_start + q`, `slot 7`!
    lr.push(LinkRangeRule {
        src_seg: segs.fold0,
        src_word_base: loc_word(gadgets.layer0.out_loc(0).0, 7),
        src_stride_log: 7,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(slots.dyn_fiber_lane_start, 7),
        dst_stride_log: 6,
        count: q,
        word_pairs: (0..5).map(|k| (k, k)).collect(),
    });
    // Fold challenges: `alpha_k` (the sum-check's `slot 3`) and `beta_k`, `[0..6]` -> `fold0`,
    // `[6..10]` -> `alg_main` `layer1.chal_lane`.
    for k in 0..6usize {
        link_ext(&mut lr, segs.alg_main, sc.pcs_ring_sc + k, 3, segs.fold0, gadgets.layer0.chal_lane(), k);
        let (bl, bs) = gadgets.layer0.beta_loc(k);
        let b = slots.pcs_fold_beta[k] as usize;
        link_ext(&mut lr, segs.alg_main, b >> 3, b & 7, segs.fold0, bl, bs);
    }
    for k in 0..4usize {
        link_ext(&mut lr, segs.alg_main, sc.pcs_ring_sc + 6 + k, 3, segs.alg_main, gadgets.layer1.chal_lane, k);
        let b = slots.pcs_fold_beta[6 + k] as usize;
        link_ext(&mut lr, segs.alg_main, b >> 3, b & 7, segs.alg_main, gadgets.layer1.chal_lane, 4 + k);
    }
    // `L_q` (`S_WORDS`) -> the layer-1 twiddle word 6.
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: SW_L_LANE_BASE * 32 + SW_W_L,
        src_stride_log: 5,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(gadgets.layer1.split_tw_lane(0), 7) + 6,
        dst_stride_log: 6,
        count: q,
        word_pairs: vec![(0, 0)],
    });

    // 9. Bit-transpose input (`lane_evals[0..64]` -> `SW_TRANSPOSE_BASE`) & output (`+6*64` -> `SigmaLayout` in `alg_aux`) + `SigmaLayout` alpha/out!
    for s in 0..8usize {
        lr.push(LinkRangeRule {
            src_seg: segs.alg_main,
            src_word_base: loc_word(slots.lane_evals_lane_start, 0),
            src_stride_log: 6,
            dst_seg: segs.words,
            dst_word_base: (SW_TRANSPOSE_BASE + s) * 32,
            dst_stride_log: 8,
            count: 8,
            word_pairs: (0..5).map(|limb| (s * 8 + limb, 18 + limb)).collect(),
        });
    }
    lr.push(LinkRangeRule {
        src_seg: segs.words,
        src_word_base: (SW_TRANSPOSE_BASE + 6 * 64) * 32,
        src_stride_log: 5,
        dst_seg: segs.alg_aux,
        dst_word_base: gadgets.sigma.base_lane * 64,
        dst_stride_log: 6,
        count: 64,
        word_pairs: (0..5).map(|limb| (18 + limb, 7 * 8 + limb)).collect(),
    });
    let (sa_l, sa_s) = gadgets.sigma.alpha_loc();
    let (so_l, so_s) = gadgets.sigma.out_loc();
    link_ext(&mut lr, segs.alg_main, (slots.pcs_alpha as usize) >> 3, (slots.pcs_alpha as usize) & 7, segs.alg_aux, sa_l, sa_s);
    link_ext(&mut lr, segs.alg_aux, so_l, so_s, segs.alg_main, (slots.pcs_sigma_mirror as usize) >> 3, (slots.pcs_sigma_mirror as usize) & 7);

    // 10. `FinalMleLayout`, `RingFrobGkr`, `SumcheckHighDeg` (`ss_prod`, `bs_prod`), and `KeccakGkrLayout` wires!
    for k in 0..STEP_FINAL_VARS {
        let (rl, rs) = gadgets.final_mle.r_hi_loc(k);
        link_ext(&mut lr, segs.alg_main, sc.pcs_ring_sc + STEP_TOTAL_FOLDS + k, 3, segs.alg_aux, rl, rs);
    }
    let (fm_l, fm_s) = gadgets.final_mle.out_loc();
    link_ext(&mut lr, segs.alg_aux, fm_l, fm_s, segs.alg_main, (slots.pcs_final_mle_mirror as usize) >> 3, (slots.pcs_final_mle_mirror as usize) & 7);

    // `RingFrobGkr` inputs (`z_hi = uni_rho[6..6+RF_WORD_VARS]`, `r_prime = pcs_r_prime[0..RF_WORD_VARS]`, `t_tab`, `alpha`, `f_alpha`, `w_eval`).
    for t in 0..RF_WORD_VARS {
        let (zl, zs) = gadgets.ring_frob.z_hi_loc(t);
        link_ext(&mut lr, segs.alg_main, sc.uni_inner + 6 + t, 3, segs.alg_aux, zl, zs);
        let (rl, rs) = gadgets.ring_frob.r_prime_loc(t);
        link_ext(&mut lr, segs.alg_main, sc.pcs_ring_sc + t, 3, segs.alg_aux, rl, rs);
    }
    for m in 0..5usize {
        let (tl, ts) = gadgets.ring_frob.t_tab_loc(m);
        link_ext(&mut lr, segs.alg_main, (slots.pcs_rf_t_tab_mirror[m] as usize) >> 3, (slots.pcs_rf_t_tab_mirror[m] as usize) & 7, segs.alg_aux, tl, ts);
    }
    let (ra_l, ra_s) = gadgets.ring_frob.alpha_loc();
    link_ext(&mut lr, segs.alg_main, (slots.pcs_alpha as usize) >> 3, (slots.pcs_alpha as usize) & 7, segs.alg_aux, ra_l, ra_s);
    let (rfa_l, rfa_s) = gadgets.ring_frob.f_alpha_loc();
    link_ext(&mut lr, segs.alg_aux, rfa_l, rfa_s, segs.alg_main, (slots.pcs_rf_f_alpha_mirror as usize) >> 3, (slots.pcs_rf_f_alpha_mirror as usize) & 7);
    let (rw_l, rw_s) = gadgets.ring_frob.w_eval_loc();
    link_ext(&mut lr, segs.alg_aux, rw_l, rw_s, segs.alg_main, (slots.pcs_w_eval_mirror as usize) >> 3, (slots.pcs_w_eval_mirror as usize) & 7);

    // `SumcheckHighDeg` (`ss_prod` & `bs_prod`): init claim, final eval, and `r_i` mirrors.
    link_ext(&mut lr, segs.alg_main, (slots.ss_e_val as usize) >> 3, (slots.ss_e_val as usize) & 7, segs.alg_aux, AUX_CANOPY_PROD_BASE, 0);
    link_ext(&mut lr, segs.alg_aux, AUX_CANOPY_PROD_BASE + gadgets.canopy_prod.count, 0, segs.alg_main, (slots.ss_prod_final_eval as usize) >> 3, (slots.ss_prod_final_eval as usize) & 7);
    for k in 0..gadgets.canopy_prod.count {
        let ds = slots.ss_prod_r_i[k];
        link_ext(&mut lr, segs.alg_aux, AUX_CANOPY_PROD_BASE + k, 1, segs.alg_main, (ds as usize) >> 3, (ds as usize) & 7);
    }
    link_ext(&mut lr, segs.alg_main, (slots.bs_e_val as usize) >> 3, (slots.bs_e_val as usize) & 7, segs.alg_aux, AUX_BSHOUT_PROD_BASE, 0);
    link_ext(&mut lr, segs.alg_aux, AUX_BSHOUT_PROD_BASE + gadgets.bshout_prod.count, 0, segs.alg_main, (slots.bs_prod_final_eval as usize) >> 3, (slots.bs_prod_final_eval as usize) & 7);
    for k in 0..gadgets.bshout_prod.count {
        let ds = slots.bs_prod_r_i[k];
        link_ext(&mut lr, segs.alg_aux, AUX_BSHOUT_PROD_BASE + k, 1, segs.alg_main, (ds as usize) >> 3, (ds as usize) & 7);
    }

    // `KeccakGkrLayout` inputs + Gruen `r_t` (`slot 3` of `keccak_main[l]`) across all 12 layers!
    for l_idx in 0..KECCAK_GKR_LAYERS {
        // Gruen `r_t`: `k in 0..13` = `r_cur_b`, `k in 13..24` = `r_cur_x`!
        if l_idx == 0 {
            for k in 0..STEP_KECCAK_LOG_INSTANCES {
                let s = slots.keccak_r0[11 + k];
                link_ext(&mut lr, segs.alg_main, (s as usize) >> 3, (s as usize) & 7, segs.alg_main, sc.keccak_main[0] + k, 3);
            }
            for k in 0..11usize {
                let s = slots.keccak_r0[k];
                link_ext(&mut lr, segs.alg_main, (s as usize) >> 3, (s as usize) & 7, segs.alg_main, sc.keccak_main[0] + STEP_KECCAK_LOG_INSTANCES + k, 3);
            }
        } else {
            // `r_cur_b` = `keccak_main[l_idx - 1]` `chals[0..13]` (`1` `LinkRangeRule` with `count = 13`!)
            lr.push(LinkRangeRule {
                src_seg: segs.alg_main,
                src_word_base: loc_word(sc.keccak_main[l_idx - 1], 4),
                src_stride_log: 6,
                dst_seg: segs.alg_main,
                dst_word_base: loc_word(sc.keccak_main[l_idx], 3),
                dst_stride_log: 6,
                count: STEP_KECCAK_LOG_INSTANCES,
                word_pairs: (0..5).map(|k| (k, k)).collect(),
            });
            // `r_cur_x` = `keccak_wire[l_idx - 1]` `chals[0..11]` (`1` `LinkRangeRule` with `count = 11`!)
            lr.push(LinkRangeRule {
                src_seg: segs.alg_main,
                src_word_base: loc_word(sc.keccak_wire[l_idx - 1], 3),
                src_stride_log: 6,
                dst_seg: segs.alg_main,
                dst_word_base: loc_word(sc.keccak_main[l_idx] + STEP_KECCAK_LOG_INSTANCES, 3),
                dst_stride_log: 6,
                count: 11,
                word_pairs: (0..5).map(|k| (k, k)).collect(),
            });
        }

        // `KeccakGkrCompactLayout` per-layer multi-lane input links (`rx[0..11]`, `rho_x[0..11]`, `ru[0..11]`)!
        if l_idx == 0 {
            lr.push(LinkRangeRule {
                src_seg: segs.alg_main,
                src_word_base: slot_word(slots.keccak_r0[0]),
                src_stride_log: 3,
                dst_seg: segs.keccak_gkr,
                dst_word_base: KeccakGkrCompactLayout::slot_word_off(0, KeccakGkrCompactLayout::SLOT_RX),
                dst_stride_log: 3,
                count: 11,
                word_pairs: (0..5).map(|k| (k, k)).collect(),
            });
        } else {
            lr.push(LinkRangeRule {
                src_seg: segs.alg_main,
                src_word_base: loc_word(sc.keccak_wire[l_idx - 1], 3),
                src_stride_log: 6,
                dst_seg: segs.keccak_gkr,
                dst_word_base: KeccakGkrCompactLayout::slot_word_off(l_idx, KeccakGkrCompactLayout::SLOT_RX),
                dst_stride_log: 3,
                count: 11,
                word_pairs: (0..5).map(|k| (k, k)).collect(),
            });
        }
        lr.push(LinkRangeRule {
            src_seg: segs.alg_main,
            src_word_base: loc_word(sc.keccak_main[l_idx] + STEP_KECCAK_LOG_INSTANCES, 4),
            src_stride_log: 6,
            dst_seg: segs.keccak_gkr,
            dst_word_base: KeccakGkrCompactLayout::slot_word_off(l_idx, KeccakGkrCompactLayout::SLOT_RHO_X),
            dst_stride_log: 3,
            count: 11,
            word_pairs: (0..5).map(|k| (k, k)).collect(),
        });
        lr.push(LinkRangeRule {
            src_seg: segs.alg_main,
            src_word_base: loc_word(sc.keccak_wire[l_idx], 3),
            src_stride_log: 6,
            dst_seg: segs.keccak_gkr,
            dst_word_base: KeccakGkrCompactLayout::slot_word_off(l_idx, KeccakGkrCompactLayout::SLOT_RU),
            dst_stride_log: 3,
            count: 11,
            word_pairs: (0..5).map(|k| (k, k)).collect(),
        });

        // Per-layer scalar links (`main_init`, `main_final`, `wire_final`, and `l=0 claim_in`).
        let mut push_kg_scalar = |src_word: usize, dst_slot: usize| {
            lr.push(LinkRangeRule {
                src_seg: segs.alg_main,
                src_word_base: src_word,
                src_stride_log: 0,
                dst_seg: segs.keccak_gkr,
                dst_word_base: KeccakGkrCompactLayout::slot_word_off(l_idx, dst_slot),
                dst_stride_log: 0,
                count: 1,
                word_pairs: (0..5).map(|k| (k, k)).collect(),
            });
        };
        if l_idx == 0 {
            push_kg_scalar(slot_word(slots.keccak_top), KeccakGkrCompactLayout::SLOT_CLAIM_IN);
        }
        push_kg_scalar(loc_word(sc.keccak_main[l_idx], 0), KeccakGkrCompactLayout::SLOT_MAIN_INIT);
        push_kg_scalar(
            loc_word(sc.keccak_main[l_idx] + 11 + STEP_KECCAK_LOG_INSTANCES, 0),
            KeccakGkrCompactLayout::SLOT_MAIN_FINAL,
        );
        push_kg_scalar(loc_word(sc.keccak_wire[l_idx] + 11, 0), KeccakGkrCompactLayout::SLOT_WIRE_FINAL);
    }

    // Cross-layer multi-lane links for `KeccakGkrCompactLayout` (`gamma`, `[finals[0..3], below]`, `claim_in[1..12]`)!
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: slot_word(slots.keccak_gamma[0]),
        src_stride_log: 3,
        dst_seg: segs.keccak_gkr,
        dst_word_base: KeccakGkrCompactLayout::slot_word_off(0, KeccakGkrCompactLayout::SLOT_GAMMA),
        dst_stride_log: 12,
        count: KECCAK_GKR_LAYERS,
        word_pairs: (0..5).map(|k| (k, k)).collect(),
    });
    {
        // `[finals[0..3], below]` packed at 4-slot stride (`stride_log = 5` words) in `alg_main` ->
        // `SLOT_FINALS..+3` (`482..485`) and `SLOT_BELOW` (`489`) in `keccak_gkr` (`stride_log = 12` words)!
        let mut pairs = Vec::with_capacity(20);
        for f in 0..3usize {
            for limb in 0..5usize {
                pairs.push((f * 8 + limb, f * 8 + limb));
            }
        }
        let below_slot_delta = KeccakGkrCompactLayout::SLOT_BELOW - KeccakGkrCompactLayout::SLOT_FINALS;
        for limb in 0..5usize {
            pairs.push((3 * 8 + limb, below_slot_delta * 8 + limb));
        }
        lr.push(LinkRangeRule {
            src_seg: segs.alg_main,
            src_word_base: slot_word(slots.keccak_finals[0][0]),
            src_stride_log: 5,
            dst_seg: segs.keccak_gkr,
            dst_word_base: KeccakGkrCompactLayout::slot_word_off(0, KeccakGkrCompactLayout::SLOT_FINALS),
            dst_stride_log: 12,
            count: KECCAK_GKR_LAYERS,
            word_pairs: pairs,
        });
    }
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: slot_word(slots.keccak_below[0]),
        src_stride_log: 5,
        dst_seg: segs.keccak_gkr,
        dst_word_base: KeccakGkrCompactLayout::slot_word_off(1, KeccakGkrCompactLayout::SLOT_CLAIM_IN),
        dst_stride_log: 12,
        count: KECCAK_GKR_LAYERS - 1,
        word_pairs: (0..5).map(|k| (k, k)).collect(),
    });

    // Bind input challenge vectors for the 4 `EqTreeLayout`s (`r_outer[0..9]`, `uni_rho[9..18]`, `r_outer[6..14]`, `uni_rho[11..17]`).
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: loc_word(sc.uni_outer, 4),
        src_stride_log: 6,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(slots.eq_be_ri.base_lane, 0),
        dst_stride_log: 3,
        count: 8,
        word_pairs: ext_pairs(0, 0),
    });
    link_ext(&mut lr, segs.alg_main, sc.uni_outer + 8, 4, segs.alg_main, slots.eq_be_ri.base_lane + 1, 0);
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: loc_word(sc.uni_inner + 9, 3),
        src_stride_log: 6,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(slots.eq_kg_slot.base_lane, 0),
        dst_stride_log: 3,
        count: 8,
        word_pairs: ext_pairs(0, 0),
    });
    link_ext(&mut lr, segs.alg_main, sc.uni_inner + 17, 3, segs.alg_main, slots.eq_kg_slot.base_lane + 1, 0);
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: loc_word(sc.uni_outer + 6, 4),
        src_stride_log: 6,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(slots.eq_word_ri.base_lane, 0),
        dst_stride_log: 3,
        count: 8,
        word_pairs: ext_pairs(0, 0),
    });
    lr.push(LinkRangeRule {
        src_seg: segs.alg_main,
        src_word_base: loc_word(sc.uni_inner + 11, 3),
        src_stride_log: 6,
        dst_seg: segs.alg_main,
        dst_word_base: loc_word(slots.eq_rho_kl_lo.base_lane, 0),
        dst_stride_log: 3,
        count: 6,
        word_pairs: ext_pairs(0, 0),
    });

    // 11. Compact all `count == 1` `LinkRangeRule`s by `(src_seg, dst_seg)` into 32-pair chunks
    //     (`2^{STEP_MIN_LINK_DIMS[2]} = 32`), keeping total rule count well below `256` (`r_vars = 8`).
    let max_pairs = 1usize << STEP_MIN_LINK_DIMS[2];
    let mut compacted: Vec<LinkRangeRule> = Vec::with_capacity(512);
    let mut singles: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
    for rule in lr {
        if rule.count == 0 || rule.word_pairs.is_empty() {
            continue;
        }
        if rule.count == 1 {
            let entry = singles.entry((rule.src_seg.0, rule.dst_seg.0)).or_default();
            for &(sw, dw) in &rule.word_pairs {
                entry.push((rule.src_word_base + sw, rule.dst_word_base + dw));
            }
        } else {
            compacted.push(rule);
        }
    }
    for ((s_id, d_id), pairs) in singles {
        for chunk in pairs.chunks(max_pairs) {
            compacted.push(LinkRangeRule {
                src_seg: SegId(s_id),
                src_word_base: 0,
                src_stride_log: 0,
                dst_seg: SegId(d_id),
                dst_word_base: 0,
                dst_stride_log: 0,
                count: 1,
                word_pairs: chunk.to_vec(),
            });
        }
    }

    // Silence helper closures if unused.
    let _ = (slot_word, ext_pairs);
    (compacted, lt)
}

/// Synthesize the complete `bit_vars = 26` witness table (`2^20 = 1,048,576` `u64` words = `8 MiB`)
/// for one `SpineStep` block (`height == 0` genesis OR `height >= 1` recursive step!).
///
/// `genesis` and `prev` are the chain's genesis tip and the tip the step starts from, each with
/// the absorbed block behind its root; `receipts` are checked and absorbed from `prev`.
pub fn synthesize_step_witness(
    vk: &StepVk,
    stmt: &StepStmt,
    genesis: &ReceiptChainTip,
    prev: &ReceiptChainTip,
    receipts: &[BushelReceipt; BATCH_LANES],
    parent_opt: Option<&ParentProofInput>,
) -> Result<Vec<u64>, StepError> {
    // 1. Validate statement & parent preconditions.
    if stmt.step_vk_digest != vk.step_vk_digest {
        return Err(StepError::BadStatement("step_vk_digest mismatch"));
    }
    if !genesis.is_consistent() || !prev.is_consistent() {
        return Err(StepError::Receipt(ReceiptStepError::BadOpening));
    }
    if genesis.state.root_bytes() != stmt.genesis_state {
        return Err(StepError::BadStatement("genesis tip is not the statement's genesis_state"));
    }
    let prev_state = &prev.state.root_bytes();
    let absorbed = execute_receipt_batch(&genesis.params(), &prev.state, receipts).map_err(StepError::Receipt)?;
    if absorbed[BATCH_LANES - 1].tip.state.root_bytes() != stmt.current_state {
        return Err(StepError::BadStatement("current_state mismatch with batch execution"));
    }

    let owned_dummy;
    let parent: &ParentProofInput = if stmt.height == 0 {
        if *prev_state != stmt.genesis_state || stmt.total_txs != BATCH_LANES as u64 {
            return Err(StepError::BadStatement("invalid genesis statement"));
        }
        owned_dummy = build_genesis_dummy_parent(vk.step_vk_digest);
        &owned_dummy
    } else {
        let p = parent_opt.ok_or(StepError::BadParent("height >= 1 requires parent proof"))?;
        if p.stmt.step_vk_digest != stmt.step_vk_digest
            || p.stmt.genesis_state != stmt.genesis_state
            || p.stmt.current_state != *prev_state
            || stmt.height != p.stmt.height + 1
            || stmt.total_txs != p.stmt.total_txs + BATCH_LANES as u64
        {
            return Err(StepError::BadParent("parent statement chaining mismatch"));
        }
        p
    };

    if parent.canopies[0].len() != CANOPY_LEAVES || parent.canopies[1].len() != CANOPY_LEAVES {
        return Err(StepError::BadParent("canopy must have 256 digests per stage"));
    }

    // 2. Replay exact parent transcript.
    let trace = record_parent_transcript(
        &vk.layout,
        &vk.segs,
        &vk.pcs_params,
        &vk.batch_sys,
        &vk.slots,
        &vk.spec_digest,
        parent,
    )
    .map_err(StepError::BadParent)?;
    let kp = &vk.keccak_plan;
    if trace.recorded.absorb_inputs.len() != kp.t_abs || trace.recorded.squeeze_inputs.len() != kp.t_refill {
        return Err(StepError::BadParent("parent transcript shape mismatch"));
    }

    let layout = &vk.layout;
    let segs = &vk.segs;
    let slots = &vk.slots;
    let sc = &slots.sc;
    let mut words = vec![0u64; layout.words()];

    // 3. Fill `S_BATCH` (`64` receipt blocks x `64` words).
    {
        let bw = &mut words[layout.word_range(segs.batch)];
        for (l, a) in absorbed.iter().enumerate() {
            bw[l * 64..l * 64 + 64].copy_from_slice(&a.slot);
        }
    }

    // 4. Fill `S_WORDS` control plane, `H_k`, `tail_block`, queries, `parent_stmt` bytes/words, `self_stmt` words.
    let mut pos0s = Vec::with_capacity(STEP_Q);
    let mut pos1s = Vec::with_capacity(STEP_Q);
    let mut off1s = Vec::with_capacity(STEP_Q);
    let mut top0s = Vec::with_capacity(STEP_Q);
    let mut top1s = Vec::with_capacity(STEP_Q);
    let mut fib_addrs = Vec::with_capacity(STEP_Q);
    {
        let sw = &mut words[layout.word_range(segs.words)];
        // `H_k` (`0..t_refill`, words `0..18`) and `tail_block` (`SW_TAIL_LANE`, words `0..17`).
        for (k, hk) in trace.recorded.hk_words.iter().enumerate() {
            sw[k * 32..k * 32 + HK_WORDS].copy_from_slice(hk);
        }
        sw[SW_TAIL_LANE * 32..SW_TAIL_LANE * 32 + RATE_WORDS].copy_from_slice(&trace.recorded.tail_block);

        // Query derivation (`0..STEP_Q`, words `18..28`).
        let pos0_mask = (1u64 << STEP_HEIGHT0) - 1;
        for q in 0..STEP_Q {
            let raw_q = trace.raw_queries[q].0;
            let pos0 = raw_q & pos0_mask;
            let top0 = pos0 >> STEP_MERKLE0_LEVELS;
            let pos1 = pos0 >> 4;
            let off1 = pos0 & 0xF;
            let top1 = pos1 >> STEP_MERKLE1_LEVELS;
            let qidx = q as u64;
            let qcarry = if q == 0 { 0 } else { compute_add1_carry((q - 1) as u64) };
            let fib_addr = (qidx << 4) ^ off1;
            let tw0_base = pos0 << 6;
            let base = (SW_Q_LANE_BASE + q) * 32;
            sw[base + SW_W_RAW_Q] = raw_q;
            sw[base + SW_W_POS0] = pos0;
            sw[base + SW_W_TOP0] = top0;
            sw[base + SW_W_POS1] = pos1;
            sw[base + SW_W_OFF1] = off1;
            sw[base + SW_W_TOP1] = top1;
            sw[base + SW_W_QIDX] = qidx;
            sw[base + SW_W_QCARRY] = qcarry;
            sw[base + SW_W_FIB_ADDR] = fib_addr;
            sw[base + SW_W_TW0_BASE] = tw0_base;
            for b in 0..4usize {
                sw[base + SW_W_POS0_SH + b] = pos0 << (63 - b);
            }

            pos0s.push(pos0 as usize);
            pos1s.push(pos1 as usize);
            off1s.push(off1 as usize);
            top0s.push(top0 as usize);
            top1s.push(top1 as usize);
            fib_addrs.push(fib_addr as usize);
        }

        // Control plane (`SW_CTRL_LANE`, `SW_PVK_IN_LANE`, `SW_DIGESTS_LANE`, `SW_ROOTS_LANE`, `SW_PARENT_WORDS_LANE`, `SW_SELF_WORDS_LANE`, `SW_PARENT_BYTES_LANE`).
        let self_w = stmt.to_words();
        let par_w = parent.stmt.to_words();
        sw[SW_SELF_WORDS_LANE * 32..SW_SELF_WORDS_LANE * 32 + STEP_STMT_WORDS].copy_from_slice(&self_w);
        sw[SW_PARENT_WORDS_LANE * 32..SW_PARENT_WORDS_LANE * 32 + STEP_STMT_WORDS].copy_from_slice(&par_w);

        let par_b = parent.stmt.to_bytes();
        for w in 0..16usize {
            sw[SW_PARENT_BYTES_LANE * 32 + w] = u64::from_le_bytes(par_b[8 * w..8 * w + 8].try_into().unwrap());
        }
        sw[SW_PARENT_BYTES_LANE * 32 + 16] = u16::from_le_bytes([par_b[128], par_b[129]]) as u64;

        let spec_dw = digest_to_words(&vk.spec_digest);
        let prog_dw = digest_to_words(&vk.prog_digest);
        let r0_dw = digest_to_words(&parent.opening.commitment.root);
        let r1_dw = digest_to_words(&parent.opening.pcs.inner_roots[0]);
        sw[SW_DIGESTS_LANE * 32..SW_DIGESTS_LANE * 32 + 7].copy_from_slice(&spec_dw);
        sw[SW_DIGESTS_LANE * 32 + 7..SW_DIGESTS_LANE * 32 + 14].copy_from_slice(&prog_dw);
        sw[SW_ROOTS_LANE * 32..SW_ROOTS_LANE * 32 + 7].copy_from_slice(&r0_dw);
        sw[SW_ROOTS_LANE * 32 + 7..SW_ROOTS_LANE * 32 + 14].copy_from_slice(&r1_dw);

        let pvk_in = pack_hash_node_input(&spec_dw, &prog_dw);
        sw[SW_PVK_IN_LANE * 32..SW_PVK_IN_LANE * 32 + 13].copy_from_slice(&pvk_in[..13]);

        let cb = SW_CTRL_LANE * 32;
        let prev_w = state_to_words(prev_state);
        sw[cb + CTRL_PREV_STATE..cb + CTRL_PREV_STATE + 4].copy_from_slice(&prev_w);
        let h = stmt.height;
        let or1 = h | (h >> 1);
        let or2 = or1 | (or1 >> 2);
        let or4 = or2 | (or2 >> 4);
        let or8 = or4 | (or4 >> 8);
        let or16 = or8 | (or8 >> 16);
        let or32 = or16 | (or16 >> 32);
        let nz_bit = or32 & 1;
        let nz_mask = 0u64.wrapping_sub(nz_bit);
        sw[cb + CTRL_OR1] = or1;
        sw[cb + CTRL_OR2] = or2;
        sw[cb + CTRL_OR4] = or4;
        sw[cb + CTRL_OR8] = or8;
        sw[cb + CTRL_OR16] = or16;
        sw[cb + CTRL_OR32] = or32;
        sw[cb + CTRL_NZ_MASK] = nz_mask;
        sw[cb + CTRL_NZ_BIT] = nz_bit;
        sw[cb + CTRL_BASE_MASK] = !nz_mask;
        sw[cb + CTRL_H_CARRY] = compute_add1_carry(par_w[15]);
        sw[cb + CTRL_TX_CARRY] = compute_add1_carry(par_w[16] >> 6);
        sw[cb + CTRL_POW_NONCE] = parent.opening.pcs.pow_nonce;
        sw[cb + CTRL_POW_SQZ] = trace.pow_sqz.0;
        sw[cb + CTRL_ZERO_WORD] = 0;

        // `wf_reg` `(pos_cur, mask)` pairs (`WF_PAIR_BASE .. +14*Q`, 2 words/lane).
        for q in 0..STEP_Q {
            for lvl in 0..STEP_MERKLE0_LEVELS {
                let p_cur = (pos0s[q] >> lvl) as u64;
                let lane = WF_PAIR_BASE + kp.m0_mask_idx(lvl, q);
                sw[2 * lane] = p_cur;
                sw[2 * lane + 1] = 0u64.wrapping_sub(p_cur & 1);
            }
            for lvl in 0..STEP_MERKLE1_LEVELS {
                let p_cur = (pos1s[q] >> lvl) as u64;
                let lane = WF_PAIR_BASE + kp.m1_mask_idx(lvl, q);
                sw[2 * lane] = p_cur;
                sw[2 * lane + 1] = 0u64.wrapping_sub(p_cur & 1);
            }
        }
    }

    // 5. Extract Stage 0 & Stage 1 fibers & bottom Merkle paths from `parent.opening.pcs.openings` (Octopus dedup -> per-query!).
    let fold_pairs: Vec<(BinExt, BinExt)> =
        trace.pcs_r_prime[..STEP_TOTAL_FOLDS].iter().copied().zip(trace.pcs_betas.iter().copied()).collect();
    let (fibers0, sibs0) = extract_stage0_openings(parent, &pos0s)?;
    let (fibers1, sibs1) = extract_stage1_openings(&vk.pcs_params, parent, &pos0s, &pos1s, &fold_pairs)?;

    // 6. Fill `S_KECCAK` (`8,192` TurboShake12 permutations: transcript + Leaf0/1 + Merkle0/1 + Canopy01 + P_VK + P_PROG)!
    let mut k_in = vec![[0u64; 25]; STEP_KECCAK_INSTANCES];
    let mut k_out = vec![[0u64; 25]; STEP_KECCAK_INSTANCES];
    let mut zero_out = [0u64; 25];
    keccak_p(&mut zero_out, 12);
    for st in &mut k_out {
        *st = zero_out;
    }
    // 6a. Transcript absorb & squeeze-clone perms.
    for a in 0..kp.t_abs {
        k_in[a] = trace.recorded.absorb_inputs[a];
        k_out[a] = trace.recorded.absorb_outputs[a];
    }
    for k in 0..kp.t_refill {
        k_in[kp.t_abs + k] = trace.recorded.squeeze_inputs[k];
        k_out[kp.t_abs + k] = trace.recorded.squeeze_outputs[k];
    }
    // 6b. Leaf0 (`4` blocks) & Leaf1 (`5` blocks) + bottom Merkle0 (`9` levels) & Merkle1 (`5` levels).
    let mut m0_top_digests = vec![[0u64; 7]; STEP_Q];
    let mut m1_top_digests = vec![[0u64; 7]; STEP_Q];
    for q in 0..STEP_Q {
        // Leaf0 (`64` `GF2_64` words = `512` bytes, `DOMAIN_LEAF = 0x1A` at byte 104 of b3).
        let f0 = &fibers0[q];
        let mut st = [0u64; 25];
        for i in 0..17 { st[i] = f0[i].0; }
        k_in[kp.k_leaf0_b0 + q] = st;
        keccak_p(&mut st, 12);
        k_out[kp.k_leaf0_b0 + q] = st;

        for i in 0..17 { st[i] ^= f0[17 + i].0; }
        k_in[kp.k_leaf0_b1 + q] = st;
        keccak_p(&mut st, 12);
        k_out[kp.k_leaf0_b1 + q] = st;

        for i in 0..17 { st[i] ^= f0[34 + i].0; }
        k_in[kp.k_leaf0_b2 + q] = st;
        keccak_p(&mut st, 12);
        k_out[kp.k_leaf0_b2 + q] = st;

        for i in 0..13 { st[i] ^= f0[51 + i].0; }
        st[13] ^= DOMAIN_LEAF as u64;
        st[16] ^= 0x80u64 << 56;
        k_in[kp.k_leaf0_b3 + q] = st;
        keccak_p(&mut st, 12);
        k_out[kp.k_leaf0_b3 + q] = st;

        let mut cur0: [u64; 7] = core::array::from_fn(|w| if w < 6 { st[w] } else { st[6] & 0xFFFF });
        for lvl in 0..STEP_MERKLE0_LEVELS {
            let sib = digest_to_words(&sibs0[q][lvl]);
            let is_right = ((pos0s[q] >> lvl) & 1) == 1;
            let (left, right) = if is_right { (&sib, &cur0) } else { (&cur0, &sib) };
            let mut m_st = pack_hash_node_input(left, right);
            let p = kp.m0_perm(lvl, q);
            k_in[p] = m_st;
            keccak_p(&mut m_st, 12);
            k_out[p] = m_st;
            cur0 = core::array::from_fn(|w| if w < 6 { m_st[w] } else { m_st[6] & 0xFFFF });
        }
        m0_top_digests[q] = cur0;

        // Leaf1 (`16` `BinExt` = `80` words = `640` bytes, `DOMAIN_LEAF = 0x1A` at byte 96 of b4).
        let f1 = &fibers1[q];
        let mut w1 = [0u64; 80];
        for e in 0..16 {
            for limb in 0..5 {
                w1[e * 5 + limb] = f1[e].0[limb].0;
            }
        }
        let mut st1 = [0u64; 25];
        for i in 0..17 { st1[i] = w1[i]; }
        k_in[kp.k_leaf1_b0 + q] = st1;
        keccak_p(&mut st1, 12);
        k_out[kp.k_leaf1_b0 + q] = st1;

        for (perm_base, off) in [(kp.k_leaf1_b1, 17usize), (kp.k_leaf1_b2, 34), (kp.k_leaf1_b3, 51)] {
            for i in 0..17 { st1[i] ^= w1[off + i]; }
            k_in[perm_base + q] = st1;
            keccak_p(&mut st1, 12);
            k_out[perm_base + q] = st1;
        }
        for i in 0..12 { st1[i] ^= w1[68 + i]; }
        st1[12] ^= DOMAIN_LEAF as u64;
        st1[16] ^= 0x80u64 << 56;
        k_in[kp.k_leaf1_b4 + q] = st1;
        keccak_p(&mut st1, 12);
        k_out[kp.k_leaf1_b4 + q] = st1;

        let mut cur1: [u64; 7] = core::array::from_fn(|w| if w < 6 { st1[w] } else { st1[6] & 0xFFFF });
        for lvl in 0..STEP_MERKLE1_LEVELS {
            let sib = digest_to_words(&sibs1[q][lvl]);
            let is_right = ((pos1s[q] >> lvl) & 1) == 1;
            let (left, right) = if is_right { (&sib, &cur1) } else { (&cur1, &sib) };
            let mut m_st = pack_hash_node_input(left, right);
            let p = kp.m1_perm(lvl, q);
            k_in[p] = m_st;
            keccak_p(&mut m_st, 12);
            k_out[p] = m_st;
            cur1 = core::array::from_fn(|w| if w < 6 { m_st[w] } else { m_st[6] & 0xFFFF });
        }
        m1_top_digests[q] = cur1;
    }

    // 6c. Unified `Canopy01[2..512]` (bottom-up from `256..512` down to `2`!).
    {
        let c0 = kp.k_canopy01;
        // Unused alignment gap `[k_merkle + 14*Q .. c0 + 2)` still sits inside `[pad_start .. pad_start + pad_len)` for `In[16] = 0x80 << 56`!
        let mut pad_st = [0u64; 25];
        pad_st[16] = 0x80u64 << 56;
        let mut pad_out = pad_st;
        keccak_p(&mut pad_out, 12);
        for z in (kp.k_merkle + (STEP_MERKLE0_LEVELS + STEP_MERKLE1_LEVELS) * STEP_Q)..(c0 + 2) {
            k_in[z] = pad_st;
            k_out[z] = pad_out;
        }
        for i in 0..256usize {
            let (left_d, right_d) = if i < 128 {
                (&parent.canopies[0][2 * i], &parent.canopies[0][2 * i + 1])
            } else {
                let j = i - 128;
                (&parent.canopies[1][2 * j], &parent.canopies[1][2 * j + 1])
            };
            let mut st = pack_hash_node_input(&digest_to_words(left_d), &digest_to_words(right_d));
            k_in[c0 + 256 + i] = st;
            keccak_p(&mut st, 12);
            k_out[c0 + 256 + i] = st;
        }
        for i in (2..256usize).rev() {
            let lo = k_out[c0 + 2 * i];
            let ro = k_out[c0 + 2 * i + 1];
            let lw: [u64; 7] = core::array::from_fn(|w| if w < 6 { lo[w] } else { lo[6] & 0xFFFF });
            let rw: [u64; 7] = core::array::from_fn(|w| if w < 6 { ro[w] } else { ro[6] & 0xFFFF });
            let mut st = pack_hash_node_input(&lw, &rw);
            k_in[c0 + i] = st;
            keccak_p(&mut st, 12);
            k_out[c0 + i] = st;
        }
    }
    // 6d. `P_VK` (`k_p_vk`) & `P_PROG` (`k_prog .. k_prog + n_prog`).
    {
        let mut st = pack_hash_node_input(&digest_to_words(&vk.spec_digest), &digest_to_words(&vk.prog_digest));
        k_in[kp.k_p_vk] = st;
        keccak_p(&mut st, 12);
        k_out[kp.k_p_vk] = st;

        let mut pst = [0u64; 25];
        for blk in 0..kp.n_prog {
            for w in 0..16 {
                pst[w] ^= vk.prog_words[blk * 16 + w];
            }
            if blk + 1 == kp.n_prog {
                pst[16] ^= (DOMAIN_GATE_TABLE as u64) | (0x80u64 << 56);
            }
            k_in[kp.k_prog + blk] = pst;
            keccak_p(&mut pst, 12);
            k_out[kp.k_prog + blk] = pst;
        }
    }
    // 6e. Receipt chain: 3-block RFC 9861 `TurboSHAKE256` absorb per receipt, plus the blocks
    //     behind `prev_state` and `genesis_state`.
    for (l, a) in absorbed.iter().enumerate() {
        let [p0, p1, p2] = absorb_permutations(&a.tip.opening);
        (k_in[kp.k_rcpt_b0 + l], k_out[kp.k_rcpt_b0 + l]) = p0;
        (k_in[kp.k_rcpt_b1 + l], k_out[kp.k_rcpt_b1 + l]) = p1;
        (k_in[kp.k_rcpt_b2 + l], k_out[kp.k_rcpt_b2 + l]) = p2;
    }
    {
        let [p0, p1, p2] = absorb_permutations(&prev.opening);
        (k_in[kp.k_rcpt_prev_b0()], k_out[kp.k_rcpt_prev_b0()]) = p0;
        (k_in[kp.k_rcpt_prev_b1()], k_out[kp.k_rcpt_prev_b1()]) = p1;
        (k_in[kp.k_rcpt_prev_b2()], k_out[kp.k_rcpt_prev_b2()]) = p2;
    }
    {
        let [p0, p1, p2] = absorb_permutations(&genesis.opening);
        (k_in[kp.k_rcpt_genesis_b0()], k_out[kp.k_rcpt_genesis_b0()]) = p0;
        (k_in[kp.k_rcpt_genesis_b1()], k_out[kp.k_rcpt_genesis_b1()]) = p1;
        (k_in[kp.k_rcpt_genesis_b2()], k_out[kp.k_rcpt_genesis_b2()]) = p2;
    }
    words[layout.word_range(segs.keccak)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(&k_in, &k_out));

    // 7. Fill `canopy` arena (`CW` planar + `Canopy0` + `Canopy1` + `P_w || const_pool`) AND `canopy_q`!
    let (final_low, final_high) = parent.opening.pcs.final_coeffs.split_at(1 << STEP_FINAL_VARS);
    let fft_layers = eval_additive_fft_layers(
        final_low,
        STEP_D0,
        STEP_TOTAL_FOLDS,
        STEP_FINAL_VARS,
        STEP_LOG_INV_RATE,
    );
    let cw = &fft_layers[0];
    {
        let cw_seg = &mut words[layout.word_range(segs.canopy)];
        write_planar_cw(cw_seg, STEP_D_FINAL, cw);
        for (i, d) in parent.canopies[0].iter().enumerate() {
            let dw = digest_to_words(d);
            cw_seg[CANOPY0_ARENA_BASE + 8 * i..CANOPY0_ARENA_BASE + 8 * i + 7].copy_from_slice(&dw);
        }
        for (i, d) in parent.canopies[1].iter().enumerate() {
            let dw = digest_to_words(d);
            cw_seg[CANOPY1_ARENA_BASE + 8 * i..CANOPY1_ARENA_BASE + 8 * i + 7].copy_from_slice(&dw);
        }
        cw_seg[CANOPY_PROG_BASE..CANOPY_PROG_BASE + vk.prog_words.len()].copy_from_slice(&vk.prog_words);
    }

    // 8. Fill `fold0` (`Layer0BaseFoldLayout`) & `S_WORDS` twiddle lanes + `alg_main` (`Layer1BaseFoldLayout`)!
    let subs = Subspaces::new(STEP_D0, STEP_WORD_VARS + 1);
    let g0_invs = subspace_g0_invs(STEP_D0, STEP_WORD_VARS + 1);
    let alphas0: [BinExt; 6] = trace.pcs_r_prime[0..6].try_into().unwrap();
    let alphas1: [BinExt; 4] = trace.pcs_r_prime[6..10].try_into().unwrap();
    let betas0: [BinExt; 6] = trace.pcs_betas[0..6].try_into().unwrap();
    let betas1: [BinExt; 4] = trace.pcs_betas[6..10].try_into().unwrap();
    let layer0_folded = {
        let f0_seg = &mut words[layout.word_range(segs.fold0)];
        vk.gadgets.layer0.fill(f0_seg, &pos0s, &fibers0, &alphas0, &betas0, &subs, &g0_invs)
    };
    {
        let sw = &mut words[layout.word_range(segs.words)];
        let basis5 = subs.step_basis(5);
        for q in 0..STEP_Q {
            let lb = (SW_TW_LANE_BASE + q) * 32;
            let tw0_base = (pos0s[q] as u64) << 6;
            for sub in 0..8usize {
                sw[lb + SW_W_TW0_SUB + sub] = tw0_base ^ ((sub as u64) << 3);
            }
            let tw5_pos0 = subs.twiddle(5, pos0s[q]).0;
            let mask_b = |b: usize| 0u64.wrapping_sub(((pos0s[q] >> b) & 1) as u64);
            let t0 = basis5[0].0 & mask_b(0);
            let t1 = basis5[1].0 & mask_b(1);
            let t2 = basis5[2].0 & mask_b(2);
            let t3 = basis5[3].0 & mask_b(3);
            sw[lb + SW_W_TW5_POS0] = tw5_pos0;
            sw[lb + SW_W_TW5_T0] = t0;
            sw[lb + SW_W_TW5_T1] = t1;
            sw[lb + SW_W_TW5_T2] = t2;
            sw[lb + SW_W_TW5_ALIGNED] = tw5_pos0 ^ t0 ^ t1 ^ t2 ^ t3;
            let ll = (SW_L_LANE_BASE + q) * 32;
            let tau = subs.step_basis(STEP_WORD_VARS);
            let mut l_terms = [0u64; 3];
            for i in 0..3usize {
                let bit = 4 + STEP_FINAL_VARS + i;
                sw[ll + SW_W_L_SH + i] = (pos0s[q] as u64) << (63 - bit);
                l_terms[i] = [1, tau[0].0, tau[1].0][i] & mask_b(bit);
            }
            sw[ll + SW_W_L_T0] = l_terms[0];
            sw[ll + SW_W_L_T1] = l_terms[1];
            sw[ll + SW_W_L] = l_terms[0] ^ l_terms[1] ^ l_terms[2];
        }
    }
    {
        let am_seg = &mut words[layout.word_range(segs.alg_main)];
        let cw_low: Vec<BinExt> = pos1s.iter().map(|&p| cw[p]).collect();
        vk.gadgets.layer1.fill(am_seg, &pos1s, &fibers1, &alphas1, &betas1, final_high[0], &cw_low, &subs, &g0_invs);
    }

    // Populate `canopy_q` (`4,096` queries: 16-packed slots `0..16` at `16*q + s` + 3-slot tail at `CANOPY_Q_TAIL_BASES`)!
    {
        let mut cq_queries = vec![(0usize, cw[0].0[0].0); 1usize << crate::circuit_layout::STEP_CANOPY_LOG_N];
        for q in 0..STEP_Q {
            for limb in 0..5usize {
                let addr = (limb << STEP_D_FINAL) | pos1s[q];
                cq_queries[16 * q + limb] = (addr, cw[pos1s[q]].0[limb].0);
            }
            for w in 0..7usize {
                cq_queries[16 * q + (5 + w)] = (CANOPY0_ARENA_BASE + (top0s[q] << 3) + w, m0_top_digests[q][w]);
            }
            for w in 0..4usize {
                cq_queries[16 * q + (12 + w)] = (CANOPY1_ARENA_BASE + (top1s[q] << 3) + w, m1_top_digests[q][w]);
            }
            for (idx, &q_base) in CANOPY_Q_TAIL_BASES.iter().enumerate() {
                let w = 4 + idx;
                cq_queries[q_base + q] = (CANOPY1_ARENA_BASE + (top1s[q] << 3) + w, m1_top_digests[q][w]);
            }
        }
        // Verify every `canopy_q` lookup matches the committed `canopy` arena (`SelfShoutCo` witness consistency!).
        let arena_w = &words[layout.word_range(segs.canopy)];
        for (q_idx, &(addr, val)) in cq_queries.iter().enumerate() {
            if arena_w[addr] != val {
                return Err(StepError::WitnessCheck(format!(
                    "canopy SelfShout lookup[{q_idx}] mismatch at addr={addr}: {val:#x} != {:#x}",
                    arena_w[addr]
                )));
            }
        }
        vk.canopy_co.fill_queries(layout, &cq_queries, &mut words);
    }

    // 9. Fill bit-transpose (`S_WORDS` `200..648`) & `SigmaLayout` (`alg_aux`).
    let sigma_val = {
        let lanes_e = &parent.opening.pcs.lane_evals[0];
        let sw = &mut words[layout.word_range(segs.words)];
        let tr_masks: [u64; 6] = [
            0x0000_0000_FFFF_FFFF,
            0x0000_FFFF_0000_FFFF,
            0x00FF_00FF_00FF_00FF,
            0x0F0F_0F0F_0F0F_0F0F,
            0x3333_3333_3333_3333,
            0x5555_5555_5555_5555,
        ];
        let tr_shifts: [u8; 6] = [32, 16, 8, 4, 2, 1];
        for i in 0..64usize {
            for limb in 0..5usize {
                sw[(SW_TRANSPOSE_BASE + i) * 32 + 18 + limb] = lanes_e[i].0[limb].0;
            }
        }
        for s in 0..6usize {
            let in_b = SW_TRANSPOSE_BASE + s * 64;
            let out_b = in_b + 64;
            let sh = tr_shifts[s];
            let mk = tr_masks[s];
            for k in 0..32usize {
                for limb in 0..5usize {
                    let a = sw[(in_b + k) * 32 + 18 + limb];
                    let b = sw[(in_b + k + 32) * 32 + 18 + limb];
                    let t = ((a >> sh) ^ b) & mk;
                    sw[(in_b + k) * 32 + 23 + limb] = t;
                    sw[(out_b + 2 * k) * 32 + 18 + limb] = a ^ (t << sh);
                    sw[(out_b + 2 * k + 1) * 32 + 18 + limb] = b ^ t;
                }
            }
        }
        let mut ck = [0u64; 320];
        let fin_b = SW_TRANSPOSE_BASE + 6 * 64;
        for bit in 0..64usize {
            for limb in 0..5usize {
                ck[limb * 64 + bit] = sw[(fin_b + bit) * 32 + 18 + limb];
            }
        }
        let aux_seg = &mut words[layout.word_range(segs.alg_aux)];
        vk.gadgets.sigma.fill(aux_seg, trace.pcs_alpha, &ck)
    };

    // 10. Fill `FinalMleLayout` & `RingFrobGkr` & `SumcheckHighDeg` (`ss_prod`, `bs_prod`) in `alg_aux`!
    let final_mle_val = {
        let aux_seg = &mut words[layout.word_range(segs.alg_aux)];
        vk.gadgets.final_mle.fill(aux_seg, final_low, &trace.pcs_r_prime[STEP_TOTAL_FOLDS..])
    };
    let (rf_w_eval_val, rf_f_alpha_val, rf_t_tab_val) = {
        let pows = powers_alpha(trace.pcs_alpha);
        let (s_tab, t_tab) = extract_ring_frob_factors(&pows);
        let aux_seg = &mut words[layout.word_range(segs.alg_aux)];
        let w_eval = vk.gadgets.ring_frob.fill(
            aux_seg,
            trace.pcs_alpha,
            &trace.pcs_r_prime,
            &trace.uni_rho[6..],
            &s_tab,
            &t_tab,
        );
        let (fl, fs) = vk.gadgets.ring_frob.f_alpha_loc();
        let f_alpha = RowBinExtRegion::read_slot(aux_seg, 3, fl, fs);
        (w_eval, f_alpha, t_tab)
    };
    let ss_prod_final = {
        let aux_seg = &mut words[layout.word_range(segs.alg_aux)];
        vk.gadgets.canopy_prod.fill(aux_seg, parent.canopy.e_val, &parent.canopy.prod_rounds, &trace.ss_r_i)
    };
    let bs_p = parent.unified.bshout.as_ref().unwrap();
    let bs_prod_final = {
        let aux_seg = &mut words[layout.word_range(segs.alg_aux)];
        vk.gadgets.bshout_prod.fill(aux_seg, bs_p.e_val, &bs_p.prod_rounds, &trace.bs_r_i)
    };

    // 11. Fill ALL scalar proof values, challenges, SumcheckChains, `Z_POW`, `nz_bit`, `parent_stmt_ext`,
    //     `dyn_fiber`, `RefillEval` scalars, and `EqTree`s in `alg_main`!
    let mut keccak_layer_inputs: Vec<KeccakLayerInputs> = Vec::with_capacity(KECCAK_GKR_LAYERS);
    {
        let am = &mut words[layout.word_range(segs.alg_main)];
        let write_slot = |am: &mut [u64], s: SlotId, v: BinExt| {
            RowBinExtRegion::write_slot(am, 3, (s as usize) >> 3, (s as usize) & 7, v);
        };

        // 11a. Write all squeezed `BinExt` challenges into `alg_main` (`alg_aux` challenges were already written by `HighDeg::fill`).
        for link in &trace.ext_links {
            if link.dst_seg == segs.alg_main {
                RowBinExtRegion::write_slot(am, 3, link.dst_lane, link.dst_slot, link.val);
            }
        }

        // 11b. Write `nz_bit`, `parent_stmt_ext`, `dyn_fiber`, `Z_POW`, `RefillEval` scalars.
        let nz_ext = BinExt::from_bit(stmt.height != 0);
        RowBinExtRegion::write_slot(am, 3, slots.nz_bit_lane, slots.nz_bit_slot, nz_ext);
        for (i, &pw) in parent.stmt.to_words().iter().enumerate() {
            write_slot(am, slots.parent_stmt_ext_slots[i], BinExt::from_gf64(GF2_64(pw)));
        }
        for q in 0..STEP_Q {
            RowBinExtRegion::write_slot(am, 3, slots.dyn_fiber_lane_start + q, 7, layer0_folded[q]);
        }
        let mut zp = BinExt::ONE;
        for p in 0..136usize {
            RowBinExtRegion::write_slot(am, 3, slots.z_pow_lane_start + p, 6, zp);
            zp *= trace.uni_tr_zeta;
        }
        // Write THIS step's own `RefillEvalSpec` scalar slots (`re_*_loc`) computed directly from
        // `trace.uni_tr_eta`, `trace.uni_rho[11..11 + log_k]`, and THIS step's `Z_PK` / `EQ_A_LO`!
        let self_re_eta = trace.uni_tr_eta;
        let self_re_rho_kl = &trace.uni_rho[11..11 + STEP_KECCAK_LOG_INSTANCES];
        let eq_rho_lo6_self = dsig_binfield::poly::eq_table(&self_re_rho_kl[..6]);
        let mut self_c_pad_sum = BinExt::ZERO;
        let mut self_w_out_refill = BinExt::ZERO;
        let mut self_w_a_sum = BinExt::ZERO;
        let mut eta_p = BinExt::ONE;
        for (k, rf) in trace.recorded.refills.iter().enumerate() {
            let z_pk = pow_ext(trace.uni_tr_zeta, rf.p_k as u64);
            let eq_sqz = dsig_binfield::poly::eq_at_index(self_re_rho_kl, kp.t_abs + k);
            let eq_a = dsig_binfield::poly::eq_at_index(&self_re_rho_kl[6..], rf.a_k >> 6)
                * eq_rho_lo6_self[rf.a_k & 63];
            self_c_pad_sum ^= eta_p * z_pk;
            self_w_out_refill ^= (eta_p * eq_sqz) * z_pk;
            self_w_a_sum ^= eta_p * eq_a;
            eta_p *= self_re_eta;
        }
        RowBinExtRegion::write_slot(am, 3, slots.re_eta_loc.0, slots.re_eta_loc.1, self_re_eta);
        for (i, &(l, s)) in slots.re_rho_kl_locs.iter().enumerate() {
            RowBinExtRegion::write_slot(am, 3, l, s, self_re_rho_kl[i]);
        }
        RowBinExtRegion::write_slot(am, 3, slots.re_c_pad_sum_loc.0, slots.re_c_pad_sum_loc.1, self_c_pad_sum);
        RowBinExtRegion::write_slot(am, 3, slots.re_w_out_refill_loc.0, slots.re_w_out_refill_loc.1, self_w_out_refill);
        RowBinExtRegion::write_slot(am, 3, slots.re_w_a_sum_loc.0, slots.re_w_a_sum_loc.1, self_w_a_sum);

        // Write the PARENT proof's `RefillEvalProof` inputs into `slots.par_re_*`!
        let re_p = parent.unified.refill_eval.as_ref().unwrap();
        write_slot(am, slots.par_re_eta, re_p.eta);
        for (i, &s) in slots.par_re_rho_kl.iter().enumerate() {
            write_slot(am, s, re_p.rho_kl[i]);
        }
        write_slot(am, slots.par_re_c_pad_sum, re_p.c_pad_sum);
        write_slot(am, slots.par_re_w_out_refill, re_p.w_out_refill);
        write_slot(am, slots.par_re_w_a_sum, re_p.w_a_sum);

        // 11c. Write scalar proof inputs & mirrors into `alg_main`.
        for (i, &le) in parent.opening.pcs.lane_evals[0].iter().enumerate() {
            RowBinExtRegion::write_slot(am, 3, slots.lane_evals_lane_start + (i >> 3), i & 7, le);
        }
        for k in 0..3 { write_slot(am, slots.batch_finals[k], parent.batch.finals[k]); }
        write_slot(am, slots.batch_seg_val, parent.batch.seg_val);

        write_slot(am, slots.keccak_top, trace.keccak_unpacked.top);
        for l_idx in 0..KECCAK_GKR_LAYERS {
            for k in 0..3 { write_slot(am, slots.keccak_finals[l_idx][k], trace.keccak_unpacked.layers[l_idx].finals[k]); }
            write_slot(am, slots.keccak_below[l_idx], trace.keccak_unpacked.layers[l_idx].below);
        }

        write_slot(am, slots.ss_read, parent.canopy.read);
        write_slot(am, slots.ss_t_val, parent.canopy.t_val);
        write_slot(am, slots.ss_e_val, parent.canopy.e_val);
        write_slot(am, slots.ss_prod_final_eval, ss_prod_final);
        for k in 0..trace.ss_r_i.len() { write_slot(am, slots.ss_prod_r_i[k], trace.ss_r_i[k]); }
        for k in 0..STEP_CANOPY_D { write_slot(am, slots.ss_prod_finals[k], parent.canopy.prod_finals[k]); }
        let (ss_oh_rounds, ss_oh_finals) = parent.canopy.one_hot.as_ref().unwrap();
        for k in 0..6 { write_slot(am, slots.ss_oh_finals[k], ss_oh_finals[k]); }
        write_slot(am, slots.ss_value, parent.canopy.value);

        for (m, fin) in parent.unified.word_finals.iter().enumerate() {
            for k in 0..3 { write_slot(am, slots.uni_word_finals[m][k], fin[k]); }
        }
        for (m, fin) in parent.unified.be_finals.iter().enumerate() {
            for k in 0..3 { write_slot(am, slots.uni_be_finals[m][k], fin[k]); }
        }
        write_slot(am, slots.bs_read, bs_p.read);
        write_slot(am, slots.bs_t_val, bs_p.t_val);
        write_slot(am, slots.bs_e_val, bs_p.e_val);
        write_slot(am, slots.bs_prod_final_eval, bs_prod_final);
        for k in 0..trace.bs_r_i.len() { write_slot(am, slots.bs_prod_r_i[k], trace.bs_r_i[k]); }
        for k in 0..STEP_BSHOUT_D { write_slot(am, slots.bs_prod_finals[k], bs_p.prod_finals[k]); }
        for k in 0..6 { write_slot(am, slots.bs_oh_finals[k], bs_p.oh_finals[k]); }

        let rf_p = parent.unified.ring_frob.as_ref().unwrap();
        write_slot(am, slots.rf_w_eval, rf_p.w_eval);
        write_slot(am, slots.rf_c_val, rf_p.c_val);
        write_slot(am, slots.rf_p_val, rf_p.p_val);
        for k in 0..5 { write_slot(am, slots.rf_t_tab[k], rf_p.t_tab[k]); }
        for k in 0..5 { write_slot(am, slots.rf_s_res[k], rf_p.s_res[k]); }
        for d in 0..5 {
            for (w, &v) in rf_p.layers[d].finals.iter().enumerate() {
                write_slot(am, slots.rf_layer_finals[d][w], v);
            }
        }
        let fg_p = parent.unified.fft_gkr.as_ref().unwrap();
        write_slot(am, slots.r4fft_cw_val, fg_p.cw_val);
        for l in 0..STEP_R4FFT_LAYERS {
            for k in 0..4 { write_slot(am, slots.r4fft_layer_finals[l][k], fg_p.layers[l].finals[k]); }
        }
        write_slot(am, slots.uni_table_val, parent.unified.table_val);

        write_slot(am, slots.pcs_sigma_mirror, sigma_val);
        write_slot(am, slots.pcs_final_mle_mirror, final_mle_val);
        write_slot(am, slots.pcs_w_eval_mirror, rf_w_eval_val);
        write_slot(am, slots.pcs_rf_f_alpha_mirror, rf_f_alpha_val);
        for m in 0..5usize {
            write_slot(am, slots.pcs_rf_t_tab_mirror[m], rf_t_tab_val[m]);
        }

        // 11d. Fill ALL 5 collapsed SumcheckChain blocks + boundary lanes in `alg_main`!
        let rd = |am: &[u64], s: SlotId| RowBinExtRegion::read_slot(am, 3, (s as usize) >> 3, (s as usize) & 7);

        // `batch_outer` & `batch_inner`
        let batch_outer_fin = fill_sumcheck_deg3(am, sc.batch_outer, BinExt::ZERO, &parent.batch.outer, &trace.batch_r_outer);
        let batch_init_inner = {
            let g = rd(am, slots.batch_gamma);
            let g2 = g.square();
            let eq_rj = dsig_binfield::poly::eq_table(&trace.batch_r_outer[..6]);
            let eq_ri = dsig_binfield::poly::eq_table(&trace.batch_r_outer[6..11]);
            let mut cs = BinExt::ZERO;
            for i in 0..vk.batch_sys.num_rows() {
                let [ca, cb, cc] = vk.batch_sys.consts[i];
                let cbs = |c: u64| {
                    let mut x = c;
                    let mut a = BinExt::ZERO;
                    while x != 0 { a ^= eq_rj[x.trailing_zeros() as usize]; x &= x - 1; }
                    a
                };
                cs ^= eq_ri[i] * (cbs(ca) ^ (g * cbs(cb)) ^ (g2 * cbs(cc)));
            }
            let [va, vb, vc] = parent.batch.finals;
            va ^ (g * vb) ^ (g2 * vc) ^ cs
        };
        let batch_inner_fin = fill_sumcheck_deg2(am, sc.batch_inner, batch_init_inner, &parent.batch.inner, &trace.batch_rho_step);

        // `keccak_main[0..12]` & `keccak_wire[0..12]`
        let mut kg_main_inits = [BinExt::ZERO; KECCAK_GKR_LAYERS];
        let mut kg_main_fins = [BinExt::ZERO; KECCAK_GKR_LAYERS];
        let mut kg_wire_inits = [BinExt::ZERO; KECCAK_GKR_LAYERS];
        let mut kg_wire_fins = [BinExt::ZERO; KECCAK_GKR_LAYERS];
        for l_idx in 0..KECCAK_GKR_LAYERS {
            let lp = &trace.keccak_unpacked.layers[l_idx];
            let rx: [BinExt; 11] = if l_idx == 0 {
                trace.keccak_r0[..11].try_into().unwrap()
            } else {
                trace.keccak_layer_ru[l_idx - 1].as_slice().try_into().unwrap()
            };
            let rb: Vec<BinExt> = if l_idx == 0 {
                trace.keccak_r0[11..].to_vec()
            } else {
                trace.keccak_layer_rho_b[l_idx - 1].clone()
            };
            let claim_in = if l_idx == 0 { trace.keccak_unpacked.top } else { trace.keccak_unpacked.layers[l_idx - 1].below };
            let ej_r = dsig_binfield::poly::eq_table(&rx);
            let mut rc = dsig_field::keccak::RC[23 - l_idx];
            let mut iota = BinExt::ZERO;
            while rc != 0 {
                iota ^= ej_r[rc.trailing_zeros() as usize];
                rc &= rc - 1;
            }
            let main_init = claim_in ^ iota;
            let mut r_ts = Vec::with_capacity(11 + STEP_KECCAK_LOG_INSTANCES);
            r_ts.extend_from_slice(&rb);
            r_ts.extend_from_slice(&rx);
            let mut main_chals = Vec::with_capacity(11 + STEP_KECCAK_LOG_INSTANCES);
            main_chals.extend_from_slice(&trace.keccak_layer_rho_b[l_idx]);
            main_chals.extend_from_slice(&trace.keccak_layer_rho_x[l_idx]);
            let main_final = fill_sumcheck_gruen(am, sc.keccak_main[l_idx], main_init, &lp.main, &r_ts, &main_chals);

            let gamma = trace.keccak_layer_gamma[l_idx];
            let wire_init = lp.finals[0] ^ (gamma * (lp.finals[1] ^ (gamma * lp.finals[2])));
            let wire_pairs: Vec<[BinExt; 2]> = lp.wiring.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
            let wire_final = fill_sumcheck_deg2(am, sc.keccak_wire[l_idx], wire_init, &wire_pairs, &trace.keccak_layer_ru[l_idx]);

            kg_main_inits[l_idx] = main_init;
            kg_main_fins[l_idx] = main_final;
            kg_wire_inits[l_idx] = wire_init;
            kg_wire_fins[l_idx] = wire_final;

            keccak_layer_inputs.push(KeccakLayerInputs {
                rx,
                rho_x: trace.keccak_layer_rho_x[l_idx].as_slice().try_into().unwrap(),
                ru: trace.keccak_layer_ru[l_idx].as_slice().try_into().unwrap(),
                gamma,
                finals: lp.finals,
                claim_in,
                main_init,
                main_final,
                wire_init,
                wire_final,
                below: lp.below,
            });
        }
        // Gruen block boundary lanes (`0..11`).
        for l_idx in 0..(KECCAK_GKR_LAYERS - 1) {
            fill_sumcheck_gruen_boundary(
                am,
                sc.keccak_main[l_idx] + 11 + STEP_KECCAK_LOG_INSTANCES,
                kg_main_fins[l_idx],
                kg_main_inits[l_idx + 1],
            );
        }

        // `SelfShoutCo` (`ss_k`, `ss_oh`, `ss_lin`) + Deg-2 Lagrange boundary lane!
        let ss_k_fin = fill_sumcheck_deg2_lagrange(am, sc.ss_k, parent.canopy.read, &parent.canopy.k_rounds, &trace.ss_r_k);
        let ss_oh_fin = fill_sumcheck_deg3(am, sc.ss_oh, BinExt::ZERO, ss_oh_rounds, &trace.ss_zp);
        let ss_lin_init = {
            let g = rd(am, slots.ss_gamma);
            let mut acc = parent.canopy.read;
            let mut gp = g;
            for &pf in &parent.canopy.prod_finals { acc ^= gp * pf; gp *= g; }
            for &of in ss_oh_finals { acc ^= gp * of; gp *= g; }
            acc
        };
        fill_sumcheck_deg2_lagrange_boundary(am, sc.ss_k + crate::circuit_layout::STEP_CANOPY_LOG_K, ss_k_fin, ss_lin_init);
        fill_sumcheck_deg2_lagrange(am, sc.ss_lin, ss_lin_init, &parent.canopy.lin_rounds, &trace.ss_rho_q);

        // `UnifiedStepCo` merged outer, `bshout`, `ring_frob`, `r4fft`, `uni_inner`.
        let uni_outer_fin = fill_sumcheck_deg3(am, sc.uni_outer, BinExt::ZERO, &parent.unified.outer, &trace.uni_r_outer);
        let bshout_k_fin = fill_sumcheck_deg2(am, sc.bshout_k, bs_p.read, &bs_p.k_rounds, &trace.bs_r_k);
        let bshout_oh_fin = fill_sumcheck_deg3(am, sc.bshout_oh, BinExt::ZERO, &bs_p.oh_rounds, &trace.bs_zp);
        let rf_sc0_fin = fill_sumcheck_deg2(am, sc.rf_sc0, rf_p.w_eval, &rf_p.sc0_rounds, &trace.rf_r0);
        let mut rf_layer_inits = [BinExt::ZERO; 5];
        let mut rf_layer_fins = [BinExt::ZERO; 5];
        {
            let mut cur_vals = vec![rf_p.p_val];
            for d in 0..5usize {
                let g = if d > 0 { rd(am, slots.rf_layer_gammas[d - 1]) } else { BinExt::ONE };
                let mut claim = BinExt::ZERO;
                let mut gp = BinExt::ONE;
                for &v in &cur_vals { claim ^= gp * v; gp *= g; }
                rf_layer_inits[d] = claim;
                rf_layer_fins[d] = fill_sumcheck_deg3(am, sc.rf_layers[d], claim, &rf_p.layers[d].rounds, &trace.rf_layer_r[d]);
                cur_vals = rf_p.layers[d].finals.clone();
            }
        }
        // Deg-3 block boundary lanes (`batch_outer -> ss_oh -> uni_outer -> bshout_oh -> rf_layers[0..5]`).
        fill_sumcheck_deg3_boundary(am, sc.batch_outer + 17, batch_outer_fin, BinExt::ZERO);
        fill_sumcheck_deg3_boundary(am, sc.ss_oh + STEP_CANOPY_DV + crate::circuit_layout::STEP_CANOPY_LOG_N, ss_oh_fin, BinExt::ZERO);
        fill_sumcheck_deg3_boundary(am, sc.uni_outer + crate::circuit_layout::STEP_OUTER_VARS, uni_outer_fin, BinExt::ZERO);
        fill_sumcheck_deg3_boundary(am, sc.bshout_oh + STEP_BSHOUT_DV + STEP_BSHOUT_LOG_N, bshout_oh_fin, rf_layer_inits[0]);
        for d in 0..4usize {
            fill_sumcheck_deg3_boundary(am, sc.rf_layers[d] + RF_I_VARS, rf_layer_fins[d], rf_layer_inits[d + 1]);
        }

        // Deg-4 monomial block + boundary lanes (`r4fft_layers[0..5]`).
        {
            let mut r4_inits = [BinExt::ZERO; STEP_R4FFT_LAYERS];
            let mut r4_fins = [BinExt::ZERO; STEP_R4FFT_LAYERS];
            let mut v_cur = fg_p.cw_val;
            for l in 0..STEP_R4FFT_LAYERS {
                r4_inits[l] = v_cur;
                let t3_base = slots.r4fft_t3_slot7_base + (sc.r4fft_layers[l] - sc.deg4_start);
                r4_fins[l] = fill_sumcheck_deg4_monomial(
                    am,
                    sc.r4fft_layers[l],
                    t3_base,
                    v_cur,
                    &fg_p.layers[l].rounds,
                    &trace.r4fft_layer_rho_j[l],
                );
                let [v00, v01, v10, v11] = fg_p.layers[l].finals;
                let [b0, b1] = trace.r4fft_betas[l];
                let lo = v00 ^ (b0 * (v00 ^ v01));
                let hi = v10 ^ (b0 * (v10 ^ v11));
                v_cur = lo ^ (b1 * (lo ^ hi));
            }
            for l in 0..(STEP_R4FFT_LAYERS - 1) {
                let q_bits = STEP_D_FINAL - 2 * l - 2;
                let b_lane = sc.r4fft_layers[l] + q_bits;
                let t3_lane = slots.r4fft_t3_slot7_base + (b_lane - sc.deg4_start);
                fill_sumcheck_deg4_monomial_boundary(am, b_lane, t3_lane, r4_fins[l], r4_inits[l + 1]);
            }
        }

        // Exact `uni_inner` init target + `pcs_ring_sc` + Deg-2 block boundary lanes!
        let uni_inner_init = compute_uni_inner_init(vk, parent, &trace, am);
        let uni_inner_fin = fill_sumcheck_deg2(am, sc.uni_inner, uni_inner_init, &parent.unified.inner, &trace.uni_rho);
        // The opening's sum-check: a fold round's `slot 1` is `c0 + beta (e0 + alpha e1)` (the EvalVm
        // asserts it from the sent `c0, e0, e1` in their own slots), so the chain's row gives
        // `c0 + alpha (c1 + alpha c2) + beta (e0 + alpha e1)`.
        let pcs = &parent.opening.pcs;
        let chain_msgs: Vec<[BinExt; 2]> = pcs
            .sumcheck
            .iter()
            .enumerate()
            .map(|(k, &[c0, c2])| {
                if k < STEP_TOTAL_FOLDS {
                    let [e0, e1] = pcs.fold_terms[k];
                    write_slot(am, slots.pcs_fold_c0[k], c0);
                    write_slot(am, slots.pcs_fold_terms[2 * k], e0);
                    write_slot(am, slots.pcs_fold_terms[2 * k + 1], e1);
                    [c0 ^ (trace.pcs_betas[k] * (e0 ^ (trace.pcs_r_prime[k] * e1))), c2]
                } else {
                    [c0, c2]
                }
            })
            .collect();
        fill_sumcheck_deg2(am, sc.pcs_ring_sc, sigma_val, &chain_msgs, &trace.pcs_r_prime);

        // Deg-2 block boundary lanes (`batch_inner -> keccak_wire[0..12] -> bshout_k -> rf_sc0 -> uni_inner -> pcs_ring_sc`).
        fill_sumcheck_deg2_boundary(am, sc.batch_inner + 12, batch_inner_fin, kg_wire_inits[0]);
        for l_idx in 0..KECCAK_GKR_LAYERS {
            let next_init = if l_idx + 1 < KECCAK_GKR_LAYERS { kg_wire_inits[l_idx + 1] } else { bs_p.read };
            fill_sumcheck_deg2_boundary(am, sc.keccak_wire[l_idx] + 11, kg_wire_fins[l_idx], next_init);
        }
        fill_sumcheck_deg2_boundary(am, sc.bshout_k + STEP_BSHOUT_LOG_K, bshout_k_fin, rf_p.w_eval);
        fill_sumcheck_deg2_boundary(am, sc.rf_sc0 + RF_I_VARS, rf_sc0_fin, uni_inner_init);
        fill_sumcheck_deg2_boundary(am, sc.uni_inner + STEP_BIT_VARS, uni_inner_fin, sigma_val);

        // 11e. Fill the 4 `EqTreeLayout`s in `alg_main` (`r_outer[0..9]`, `uni_rho[9..18]`, `r_outer[6..14]`, `uni_rho[11..17]`).
        slots.eq_be_ri.fill(am, &trace.uni_r_outer[0..9]);
        slots.eq_kg_slot.fill(am, &trace.uni_rho[9..18]);
        slots.eq_word_ri.fill(am, &trace.uni_r_outer[6..14]);
        slots.eq_rho_kl_lo.fill(am, &trace.uni_rho[11..17]);
    }

    // 12. Fill `KeccakGkrCompactLayout` (`keccak_gkr`), and `Z_PK` & `EQ_A_LO` (`alg_aux`)!
    {
        let nz_ext = BinExt::from_bit(stmt.height != 0);
        let kg = &mut words[layout.word_range(segs.keccak_gkr)];
        let layers_arr: [KeccakLayerInputs; KECCAK_GKR_LAYERS] = keccak_layer_inputs.try_into().unwrap();
        vk.gadgets.keccak_gkr.fill(kg, nz_ext, &layers_arr);

        let aux = &mut words[layout.word_range(segs.alg_aux)];
        let eq_rho_lo6 = dsig_binfield::poly::eq_table(&trace.uni_rho[11..17]);
        for (k, rf) in trace.recorded.refills.iter().enumerate() {
            RowBinExtRegion::write_slot(aux, 3, AUX_ZPK_BASE + (k >> 3), k & 7, pow_ext(trace.uni_tr_zeta, rf.p_k as u64));
            RowBinExtRegion::write_slot(aux, 3, AUX_EQ_A_LO_BASE + (k >> 3), k & 7, eq_rho_lo6[rf.a_k & 63]);
        }
    }

    // 13. Execute `EvalVmProgram` on the full table (writes `const_pool`, all bank lanes, all external mirrors, and all asserts)!
    vk.vm_program.execute(layout, &mut words);

    // 14. Fill `bshout_ind` (`0..200` dynamic fiber addresses + `200..q_end` static addresses from `P_w`, rest `zero_slot`)!
    {
        let bs = vk.spec.bshout.as_ref().unwrap();
        let bi_w = &mut words[layout.word_range(segs.bshout_ind)];
        let zero_enc = bs.encode_ind_word(vk.vm_program.geom.zero_slot() as usize);
        bi_w.fill(zero_enc);
        for q in 0..STEP_BSHOUT_DYN_END {
            bi_w[q] = bs.encode_ind_word(fib_addrs[q]);
        }
        let static_q_cnt = vk.q_end - STEP_BSHOUT_DYN_END;
        let addr_mask = (1u64 << STEP_BSHOUT_LOG_K) - 1;
        for j in 0..static_q_cnt {
            let pw = vk.prog_words[vk.const_bytes_words + j / 4];
            let addr = ((pw >> (16 * (j % 4))) & addr_mask) as usize;
            bi_w[STEP_BSHOUT_DYN_END + j] = bs.encode_ind_word(addr);
        }
    }

    // 15. Verify full local witness satisfaction before returning!
    let self_w = stmt.to_words();
    vk.spec
        .check_witness(&Bits { layout, words: &words }, &self_w)
        .map_err(StepError::WitnessCheck)?;

    Ok(words)
}

/// Compute exact `uni_inner` init target directly from parent proof & squeezed challenges in `alg_main`.
fn compute_uni_inner_init(
    vk: &StepVk,
    parent: &ParentProofInput,
    trace: &ParentTranscriptTrace,
    am: &[u64],
) -> BinExt {
    let slots = &vk.slots;
    let rd = |s: SlotId| RowBinExtRegion::read_slot(am, 3, (s as usize) >> 3, (s as usize) & 7);

    let alpha_in = rd(slots.uni_alpha_in);
    let mut a_cur = BinExt::ONE;
    let mut next_a = || {
        let v = a_cur;
        a_cur *= alpha_in;
        v
    };

    let mut target = BinExt::ZERO;
    for v in [
        parent.batch.seg_val,
        trace.keccak_unpacked.top,
        trace.keccak_unpacked.layers[KECCAK_GKR_LAYERS - 1].below,
        parent.canopy.t_val,
        parent.canopy.value,
    ] {
        target ^= next_a() * v;
    }

    let gw = rd(slots.uni_gamma_w);
    let gw2 = gw.square();
    let eq_rj = dsig_binfield::poly::eq_table(&trace.uni_r_outer[..6]);
    for (m, reg) in vk.spec.word_regions.iter().enumerate() {
        let sc = next_a();
        let rv = reg.row_vars();
        let r_i = &trace.uni_r_outer[6..6 + rv];
        let r_lane = &trace.uni_r_outer[6 + rv..6 + rv + reg.lane_vars];
        let cs = crate::structured::StructuredWordCo::eval_region_const_sum(reg, &eq_rj, r_i, r_lane, gw);
        let [va, vb, vc] = parent.unified.word_finals[m];
        target ^= sc * (va ^ (gw * vb) ^ (gw2 * vc) ^ cs);
    }

    let gbe = rd(slots.uni_gamma_be);
    let gbe2 = gbe.square();
    for (m, reg) in vk.spec.binext_regions.iter().enumerate() {
        let sc = next_a();
        let rv = reg.row_vars();
        let r_i = &trace.uni_r_outer[..rv];
        let r_lane = &trace.uni_r_outer[rv..rv + reg.lane_vars];
        let cs = crate::structured::RowSimdBinExtCo::eval_region_const_sum(reg, r_i, r_lane, gbe);
        let [va, vb, vc] = parent.unified.be_finals[m];
        target ^= sc * (va ^ (gbe * vb) ^ (gbe2 * vc) ^ cs);
    }

    let sc_link = next_a();
    let tau_r: Vec<BinExt> = slots.uni_tau_r.iter().map(|&s| rd(s)).collect();
    let eq_tr = dsig_binfield::poly::eq_table(&tau_r);
    let beta_f = rd(slots.uni_beta_f);
    let mut dyn_sum = BinExt::ZERO;
    for (fi, &val) in parent.stmt.to_words().iter().enumerate() {
        dyn_sum ^= eq_tr[fi].mul_gf64(GF2_64(val));
    }
    target ^= (sc_link * beta_f) * dyn_sum;

    // BinExtShout
    let bs_p = parent.unified.bshout.as_ref().unwrap();
    let g_ind = rd(slots.bs_gamma_ind);
    let mut bs_ind = BinExt::ZERO;
    let mut gp = BinExt::ONE;
    for &pf in &bs_p.prod_finals { bs_ind ^= gp * pf; gp *= g_ind; }
    for &of in &bs_p.oh_finals { bs_ind ^= gp * of; gp *= g_ind; }
    target ^= (next_a() * bs_p.t_val) ^ (next_a() * bs_p.read) ^ (next_a() * bs_ind);

    // RingFrobGkr
    let rf_p = parent.unified.ring_frob.as_ref().unwrap();
    let rf_lin = crate::ring_frob_gkr::RingFrobGkrSpec::compute_linear_target(
        rf_p.w_eval,
        &rf_p.t_tab,
        &rf_p.s_res,
        &rf_p.layers[4].finals,
        &trace.rf_layer_r[4],
        rd(slots.rf_beta_f),
        rd(slots.rf_beta_rf),
    );
    target ^= next_a() * rf_lin;

    // Radix4FftGkr
    let fg_p = parent.unified.fft_gkr.as_ref().unwrap();
    let mut v_cur = fg_p.cw_val;
    for l in 0..STEP_R4FFT_LAYERS {
        let [v00, v01, v10, v11] = fg_p.layers[l].finals;
        let [b0, b1] = trace.r4fft_betas[l];
        let lo = v00 ^ (b0 * (v00 ^ v01));
        let hi = v10 ^ (b0 * (v10 ^ v11));
        v_cur = lo ^ (b1 * (lo ^ hi));
    }
    target ^= (next_a() * fg_p.cw_val) ^ (next_a() * v_cur);

    // RefillEval
    let re_p = parent.unified.refill_eval.as_ref().unwrap();
    let beta_re = rd(slots.re_beta_re);
    let mut re_t = BinExt::ZERO;
    let mut bp = BinExt::ONE;
    let mut msg = vec![re_p.eta];
    msg.extend_from_slice(&re_p.rho_kl);
    msg.extend_from_slice(&[re_p.c_pad_sum, re_p.w_out_refill, re_p.w_a_sum, re_p.c_pad_sum, re_p.w_out_refill, re_p.w_a_sum]);
    for v in msg { re_t ^= bp * v; bp *= beta_re; }
    target ^= next_a() * re_t;

    // Transcript public target
    let sc_tr = next_a();
    let ts_spec = vk.spec.transcript.as_ref().unwrap();
    target ^= sc_tr * ts_spec.eval_public_target(trace.uni_tr_zeta, trace.uni_tr_eta, rd(slots.uni_tr_refill_scale));
    target
}

/// Unpack Stage 0 Octopus-deduplicated `TreeOpening` (`openings[0]`) into per-query `64 x GF2_64` fibers
/// and `STEP_MERKLE0_LEVELS = 9` bottom sibling digests.
fn extract_stage0_openings(
    parent: &ParentProofInput,
    pos0s: &[usize],
) -> Result<(Vec<[GF2_64; 64]>, Vec<[Digest; STEP_MERKLE0_LEVELS]>), StepError> {
    if parent.opening.pcs.openings.len() < 2 {
        return Err(StepError::BadParent("missing PCS openings"));
    }
    let op = &parent.opening.pcs.openings[0];
    // Genesis dummy parent has 1 zero fiber & empty siblings -> fill canonical zero-tree paths!
    if op.siblings.is_empty() && op.base_fibers.len() == 64 && op.base_fibers.iter().all(|&x| x == GF2_64::ZERO) {
        let mut h = hash_leaf_gf64(&[GF2_64::ZERO; 64]);
        let mut zero_sibs = [[0u8; 50]; STEP_MERKLE0_LEVELS];
        for s in &mut zero_sibs {
            *s = h;
            h = hash_node(&h, &h);
        }
        return Ok((vec![[GF2_64::ZERO; 64]; pos0s.len()], vec![zero_sibs; pos0s.len()]));
    }

    let mut unique: Vec<usize> = pos0s.to_vec();
    unique.sort_unstable();
    unique.dedup();
    if op.base_fibers.len() != unique.len() * 64 {
        return Err(StepError::BadParent("Stage 0 base_fibers length mismatch"));
    }
    let mut fiber_map: BTreeMap<usize, [GF2_64; 64]> = BTreeMap::new();
    let mut leaf_hashes: BTreeMap<usize, Digest> = BTreeMap::new();
    for (idx, &pos) in unique.iter().enumerate() {
        let fib: [GF2_64; 64] = op.base_fibers[idx * 64..(idx + 1) * 64].try_into().unwrap();
        leaf_hashes.insert(pos, hash_leaf_gf64(&fib));
        fiber_map.insert(pos, fib);
    }

    // Walk Octopus levels `0..STEP_HEIGHT0`, recording every queried node's sibling at levels `0..STEP_MERKLE0_LEVELS`!
    let sib_map = reconstruct_octopus_siblings(&leaf_hashes, &op.siblings, crate::circuit_layout::STEP_HEIGHT0, STEP_MERKLE0_LEVELS)?;
    let fibers = pos0s.iter().map(|p| fiber_map[p]).collect();
    let sibs = pos0s
        .iter()
        .map(|&p| core::array::from_fn(|lvl| sib_map[lvl][&(p >> lvl)]))
        .collect();
    Ok((fibers, sibs))
}

/// Unpack Stage 1 Octopus-deduplicated `TreeOpening` (`openings[1]`) into per-query `16 x BinExt` fibers
/// and `STEP_MERKLE1_LEVELS = 5` bottom sibling digests. The proof sends a stage-1 fiber without the
/// symbols stage 0 folds to; they are put back from the stage-0 fibers and the fold challenges
/// ([`OpenedFibers::rebuild`]), and the fold gadgets constrain them.
fn extract_stage1_openings(
    pcs_params: &BinPcsParams,
    parent: &ParentProofInput,
    pos0s: &[usize],
    pos1s: &[usize],
    fold_challenges: &[(BinExt, BinExt)],
) -> Result<(Vec<[BinExt; 16]>, Vec<[Digest; STEP_MERKLE1_LEVELS]>), StepError> {
    let op = &parent.opening.pcs.openings[1];
    if op.siblings.is_empty() && op.ext_fibers.len() == 16 && op.ext_fibers.iter().all(|&x| x == BinExt::ZERO) {
        let mut h = hash_leaf_ext(&[BinExt::ZERO; 16]);
        let mut zero_sibs = [[0u8; 50]; STEP_MERKLE1_LEVELS];
        for s in &mut zero_sibs {
            *s = h;
            h = hash_node(&h, &h);
        }
        return Ok((vec![[BinExt::ZERO; 16]; pos1s.len()], vec![zero_sibs; pos1s.len()]));
    }

    let mut unique0: Vec<usize> = pos0s.to_vec();
    unique0.sort_unstable();
    unique0.dedup();
    let subs = Subspaces::new(STEP_D0, STEP_WORD_VARS + 1);
    let rebuilt = OpenedFibers::rebuild(pcs_params, &parent.opening.pcs, unique0, fold_challenges, &subs)
        .map_err(|_| StepError::BadParent("Stage 1 ext_fibers length mismatch"))?;
    let stage1 = &rebuilt.stages[1];
    let mut unique: Vec<usize> = pos1s.to_vec();
    unique.sort_unstable();
    unique.dedup();
    if stage1.queries != unique {
        return Err(StepError::BadParent("Stage 1 fiber indices"));
    }
    let mut fiber_map: BTreeMap<usize, [BinExt; 16]> = BTreeMap::new();
    let mut leaf_hashes: BTreeMap<usize, Digest> = BTreeMap::new();
    for (&pos, fib) in unique.iter().zip(stage1.fibers.chunks_exact(16)) {
        let fib: [BinExt; 16] = fib.try_into().unwrap();
        leaf_hashes.insert(pos, hash_leaf_ext(&fib));
        fiber_map.insert(pos, fib);
    }

    let sib_map = reconstruct_octopus_siblings(&leaf_hashes, &op.siblings, crate::circuit_layout::STEP_HEIGHT1, STEP_MERKLE1_LEVELS)?;
    let fibers = pos1s.iter().map(|p| fiber_map[p]).collect();
    let sibs = pos1s
        .iter()
        .map(|&p| core::array::from_fn(|lvl| sib_map[lvl][&(p >> lvl)]))
        .collect();
    Ok((fibers, sibs))
}

/// Replay `dsig_binfield::merkle::root_from_opening` level-by-level, returning `sib_map[lvl][node_idx] = sibling_digest`
/// for `lvl in 0..keep_levels`!
fn reconstruct_octopus_siblings(
    leaf_hashes: &BTreeMap<usize, Digest>,
    siblings: &[Digest],
    height: usize,
    keep_levels: usize,
) -> Result<Vec<BTreeMap<usize, Digest>>, StepError> {
    let mut layer: Vec<(usize, Digest)> = leaf_hashes.iter().map(|(&idx, &d)| (idx, d)).collect();
    let mut sib_cursor = 0usize;
    let mut out = vec![BTreeMap::new(); keep_levels];

    for lvl in 0..height {
        let mut next: Vec<(usize, Digest)> = Vec::with_capacity(layer.len());
        let mut i = 0usize;
        while i < layer.len() {
            let (idx, d) = layer[i];
            let sib_idx = idx ^ 1;
            let (left, right, sib_d) = if i + 1 < layer.len() && layer[i + 1].0 == sib_idx {
                let sd = layer[i + 1].1;
                if lvl < keep_levels {
                    out[lvl].insert(idx, sd);
                    out[lvl].insert(sib_idx, d);
                }
                i += 2;
                (d, sd, sd)
            } else {
                if sib_cursor >= siblings.len() {
                    return Err(StepError::BadParent("truncated Octopus sibling list"));
                }
                let sd = siblings[sib_cursor];
                sib_cursor += 1;
                if lvl < keep_levels {
                    out[lvl].insert(idx, sd);
                }
                i += 1;
                if (idx & 1) == 0 { (d, sd, sd) } else { (sd, d, sd) }
            };
            let _ = sib_d;
            next.push((idx >> 1, hash_node(&left, &right)));
        }
        layer = next;
    }
    if sib_cursor != siblings.len() {
        return Err(StepError::BadParent("trailing Octopus siblings"));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::receipt_step::ReceiptChainParams;

    /// The final codeword of the parent's `2^12 + 1` coefficients is the codeword of the low
    /// `2^12` (what the FFT GKR proves `CW` to be) plus `c_H` times the step-22 coordinate of the
    /// point, which is what the layer-1 gadget checks at each query; and the words region's
    /// `L_q = b_0 + b_1 tau_0 + b_2 tau_1` is that coordinate.
    #[test]
    fn final_codeword_is_low_codeword_plus_high_coordinate() {
        let params = build_step_pcs_params();
        assert_eq!(params.queries, STEP_Q);
        let subs = Subspaces::new(STEP_D0, STEP_WORD_VARS + 1);
        let mut rng = dsig_field::rng::SplitMix64::new(0xF1A1);
        let coeffs: Vec<BinExt> = (0..(1usize << STEP_FINAL_VARS) + 1)
            .map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))))
            .collect();
        let full = dsig_binfield::pcs::final_codeword(&params, &coeffs, &subs);
        let low = &eval_additive_fft_layers(&coeffs[..1 << STEP_FINAL_VARS], STEP_D0, STEP_TOTAL_FOLDS, STEP_FINAL_VARS, STEP_LOG_INV_RATE)[0];
        let high = coeffs[1 << STEP_FINAL_VARS];
        let tau = subs.step_basis(STEP_WORD_VARS);
        assert_eq!(full.len(), 1 << STEP_D_FINAL);
        for p in 0..1usize << STEP_D_FINAL {
            let l = subs.point(STEP_WORD_VARS, p >> STEP_FINAL_VARS);
            assert_eq!(full[p], low[p] ^ high.mul_gf64(l), "point {p}");
            let bit = |i: usize| ((p >> (STEP_FINAL_VARS + i)) & 1) as u64;
            assert_eq!(l.0, bit(0) ^ (tau[0].0 & 0u64.wrapping_sub(bit(1))) ^ (tau[1].0 & 0u64.wrapping_sub(bit(2))));
        }
        assert!(full.iter().zip(low).any(|(a, b)| a != b));
    }

    #[test]
    fn measure_vm_demand() {
        let (layout, segs) = build_step_layout();
        let pcs_params = build_step_pcs_params();
        let (batch_sys, _, _) = build_fixed_coprocessors(&layout, &segs);
        let slots = ParentSlots::build();
        let gadgets = StepGadgets::build(&segs);
        let geom = build_vm_geometry(&segs, &slots);
        let dummy_parent = build_genesis_dummy_parent([0u8; 50]);
        let trace = record_parent_transcript(
            &layout, &segs, &pcs_params, &batch_sys, &slots, &[0u8; 50], &dummy_parent,
        ).unwrap();
        let t_abs = trace.recorded.absorb_inputs.len();
        let t_refill = trace.recorded.squeeze_inputs.len();
        let (const_bytes_table, const_bytes_words_vec) = ConstBytesTable::from_const_runs(
            segs.canopy,
            CANOPY_PROG_BASE,
            CANOPY_CONST_BLOCK_BITS,
            &trace.recorded.const_runs,
        );
        let const_bytes_words = const_bytes_words_vec.len();
        let q_zpk_lanes = t_refill.div_ceil(8);
        let q_end = STEP_BSHOUT_DYN_END + 7 * KECCAK_GKR_LAYERS + 16 * q_zpk_lanes + geom.total_bshout_queries();
        let pw_lanes = (q_end - STEP_BSHOUT_DYN_END).div_ceil(4);
        let pw_words = pw_lanes.next_multiple_of(16);
        let n_prog = (const_bytes_words + pw_words + geom.max_consts() * 8) / 16;
        let kp = KeccakPlan::build(t_abs, t_refill, n_prog);
        let subs = Subspaces::new(STEP_D0, STEP_WORD_VARS + 1);
        let g0_invs = subspace_g0_invs(STEP_D0, STEP_WORD_VARS + 1);
        let word_regions = build_word_regions(&segs, &kp, &subs, const_bytes_words, pw_lanes);
        let binext_regions = build_binext_regions(&segs, &slots, &gadgets, &geom, &subs, &g0_invs);
        let (link_ranges, link_triples) = build_links(&segs, &slots, &gadgets, &geom, &kp, const_bytes_words, pw_words);
        let spec = UnifiedStepSpec {
            word_regions,
            binext_regions,
            link_ranges,
            link_triples,
            dynamic_positions: (0..STEP_STMT_WORDS).map(|i| layout.word_range(segs.words).start + SW_SELF_WORDS_LANE * 32 + i).collect(),
            min_link_dims: STEP_MIN_LINK_DIMS,
            bshout: Some(BinExtShoutSpec { arena_seg: segs.alg_main, log_k: STEP_BSHOUT_LOG_K, ind_seg: segs.bshout_ind, log_n: STEP_BSHOUT_LOG_N, val_sources: vec![] }),
            ring_frob: Some(gadgets.ring_frob),
            fft_gkr: Some(gadgets.fft_gkr),
            refill_eval: Some(RefillEvalSpec {
                data_seg: segs.alg_aux, data_lane_vars: 12, zpk_lane_start: AUX_ZPK_BASE, eq_a_lo_lane_start: AUX_EQ_A_LO_BASE,
                scalar_seg: segs.alg_main, scalar_lane_vars: 13, eta_loc: slots.re_eta_loc, rho_kl_locs: slots.re_rho_kl_locs.clone(),
                c_pad_sum_loc: slots.re_c_pad_sum_loc, w_out_refill_loc: slots.re_w_out_refill_loc, w_a_sum_loc: slots.re_w_a_sum_loc,
                t_abs, t_refill, a_hi_runs: RefillEvalSpec::runs_from_refills(&trace.recorded.refills),
            }),
            transcript: Some(TranscriptCheckSpec {
                keccak_seg: segs.keccak, hk_seg: segs.words, hk_base_word: 0, hk_stride_words: 32,
                tail_seg: segs.words, tail_base_word: SW_TAIL_LANE * 32, t_abs, t_refill,
                tail_len: trace.recorded.tail_len, refills: trace.recorded.refills.clone(),
                const_runs: Vec::new(),
                const_bytes_table: Some(const_bytes_table),
                witness_spans: TranscriptCheckSpec::coalesce_spans(&trace.recorded.witness_spans),
            }),
            squeeze: Some(SqueezeCheckSpec {
                keccak_seg: segs.keccak,
                t_abs,
                refill_runs: SqueezeCheckSpec::coalesce_refill_used(&trace.recorded.refill_used_words),
                dst_spans: SqueezeCheckSpec::coalesce_dst_spans(&trace.squeeze_dst_spans),
            }),
        };
        let huge_geom = EvalVmGeometry {
            arena_seg: segs.alg_main,
            arena_lane_vars: 13,
            const_slots: (0..512u16).collect(),
            mul2_banks: vec![VmLaneBank { seg: segs.alg_main, lane_vars: 13, lane_start: 0, num_lanes: 8000, mirror_lane_start: 0 }],
            dot2_banks: vec![VmLaneBank { seg: segs.alg_main, lane_vars: 13, lane_start: 0, num_lanes: 8000, mirror_lane_start: 0 }],
            dot2_pair_banks: vec![VmLaneBank { seg: segs.alg_main, lane_vars: 13, lane_start: 0, num_lanes: 4000, mirror_lane_start: 0 }],
            eq2_banks: vec![VmLaneBank { seg: segs.alg_main, lane_vars: 13, lane_start: 0, num_lanes: 4000, mirror_lane_start: 0 }],
            xor7_banks: vec![VmLaneBank { seg: segs.alg_main, lane_vars: 13, lane_start: 0, num_lanes: 4000, mirror_lane_start: 0 }],
            fma2_banks: vec![VmLaneBank { seg: segs.alg_main, lane_vars: 13, lane_start: 0, num_lanes: 8000, mirror_lane_start: 0 }],
            assert_ranges: vec![VmAssertRange { lane_start: 0, lane_count: 512, slot_idx: 0 }],
            nz_bit_lane: slots.nz_bit_lane,
            nz_bit_slot: slots.nz_bit_slot as u32,
        };
        let prog = compile_parent_verifier_vm(&layout, &segs, &batch_sys, &slots, &spec, huge_geom);
        let mul2_l = prog.mul2_ops[0].len().div_ceil(2);
        let dot2_l = prog.dot2_ops[0].len();
        let dot2p_l = prog.dot2_pair_ops[0].len();
        let eq2_l = prog.eq2_ops[0].len();
        let xor7_l = prog.xor7_ops[0].len();
        let fma2_l = prog.fma2_ops[0].len().div_ceil(2);
        let q_vm = mul2_l * 4 + dot2_l * 4 + dot2p_l * 4 + eq2_l * 5 + xor7_l * 7 + fma2_l * 6 + prog.assert_addrs.len();
        println!(
            "EXACT VM DEMAND: mul2={} ops ({} L), dot2={} L, dot2p={} L, eq2={} L, xor7={} L, fma2={} ops ({} L) | tot_L={} | consts={} asserts={} q_vm={} q_total_est={}",
            prog.mul2_ops[0].len(), mul2_l, dot2_l, dot2p_l, eq2_l, xor7_l, prog.fma2_ops[0].len(), fma2_l,
            mul2_l + dot2_l + dot2p_l + eq2_l + xor7_l + fma2_l,
            prog.const_pool.len(), prog.assert_addrs.len(), q_vm,
            STEP_BSHOUT_DYN_END + 7 * KECCAK_GKR_LAYERS + 16 * q_zpk_lanes + q_vm
        );
        println!(
            "  spec: t_abs={} t_refill={} cb_words={} n_prog={} keccak_total={} | link_ranges={} link_triples={} link_dims={:?} | vm_lane_start={} | sqz_runs={} sqz_spans={}",
            t_abs, t_refill, const_bytes_words, n_prog, kp.total_used,
            spec.link_ranges.len(), spec.link_triples.len(), spec.link_dims(), slots.vm_lane_start,
            spec.squeeze.as_ref().unwrap().refill_runs.len(),
            spec.squeeze.as_ref().unwrap().dst_spans.len(),
        );
        println!(
            "  word_rows={:?} be_rows={:?}",
            spec.word_regions.iter().map(|r| r.rows.len()).collect::<Vec<_>>(),
            spec.binext_regions.iter().map(|r| r.rows.len()).collect::<Vec<_>>(),
        );
    }

    #[test]
    fn step_vk_build_and_genesis_witness_check() {
        let vk = StepVk::build();
        let kp = &vk.keccak_plan;
        println!(
            "StepVk built! bit_vars={} Q={} pow_bits={} | Keccak={}/{} (t_abs={}, t_refill={}, n_prog={})",
            vk.layout.bit_vars(),
            STEP_Q,
            STEP_POW_BITS,
            kp.total_used,
            STEP_KECCAK_INSTANCES,
            kp.t_abs,
            kp.t_refill,
            kp.n_prog
        );
        println!(
            "  word_regions rows: {:?}",
            vk.spec.word_regions.iter().map(|r| r.rows.len()).collect::<Vec<_>>()
        );
        println!(
            "  binext_regions rows: {:?}",
            vk.spec.binext_regions.iter().map(|r| r.rows.len()).collect::<Vec<_>>()
        );
        println!(
            "  links: ranges={} triples={} | bshout_q={}/{} | EvalVm consts={}/{} asserts={}/{} ops={}",
            vk.spec.link_ranges.len(),
            vk.spec.link_triples.len(),
            vk.q_end,
            1usize << STEP_BSHOUT_LOG_N,
            vk.vm_program.const_pool.len(),
            vk.vm_program.geom.max_consts(),
            vk.vm_program.assert_addrs.len(),
            vk.vm_program.geom.max_asserts(),
            vk.vm_program.exec_order.len(),
        );
        println!(
            "  EvalVm banks used: Mul2={}/{} Dot2={}/{} Dot2Pair={}/{} Eq2={}/{} Xor7={}/{} Fma2={}/{}",
            vk.vm_program.mul2_ops.iter().map(|v| v.len().div_ceil(2)).sum::<usize>(),
            vk.vm_program.geom.mul2_banks.iter().map(|b| b.num_lanes).sum::<usize>(),
            vk.vm_program.dot2_ops.iter().map(Vec::len).sum::<usize>(),
            vk.vm_program.geom.dot2_banks.iter().map(|b| b.num_lanes).sum::<usize>(),
            vk.vm_program.dot2_pair_ops.iter().map(Vec::len).sum::<usize>(),
            vk.vm_program.geom.dot2_pair_banks.iter().map(|b| b.num_lanes).sum::<usize>(),
            vk.vm_program.eq2_ops.iter().map(Vec::len).sum::<usize>(),
            vk.vm_program.geom.eq2_banks.iter().map(|b| b.num_lanes).sum::<usize>(),
            vk.vm_program.xor7_ops.iter().map(Vec::len).sum::<usize>(),
            vk.vm_program.geom.xor7_banks.iter().map(|b| b.num_lanes).sum::<usize>(),
            vk.vm_program.fma2_ops.iter().map(|v| v.len().div_ceil(2)).sum::<usize>(),
            vk.vm_program.geom.fma2_banks.iter().map(|b| b.num_lanes).sum::<usize>(),
        );

        let params = ReceiptChainParams {
            asset_id: 9,
            anchor_era: 40,
            nullifier_floor: crate::receipt_step::digest50_from_u64(1000),
        };
        let genesis = params.genesis_tip();
        let receipts: [BushelReceipt; BATCH_LANES] = core::array::from_fn(|l| {
            let k = l as u64;
            let mut nf = crate::receipt_step::digest50_from_u64(1001 + 7 * k);
            nf[49] = 0x11;
            let mut vk_d = crate::receipt_step::digest50_from_u64(0x5EED ^ k);
            vk_d[49] = 0x22;
            let mut pre_c = crate::receipt_step::digest50_from_u64(k.wrapping_mul(5) + 1);
            pre_c[49] = 0x33;
            let mut post_c = crate::receipt_step::digest50_from_u64(k.wrapping_mul(11) + 2);
            post_c[49] = 0x44;
            BushelReceipt {
                bushel_id: 3,
                vk_digest: vk_d,
                instance_id: k,
                prev_commit: pre_c,
                post_commit: post_c,
                nullifier: nf,
                asset_id: 9,
                amt_in: if l % 2 == 0 { 100 + k } else { 0 },
                amt_out: if l % 2 == 0 { 0 } else { 90 },
                era: 40 + (k % 3),
                step_proof_tag: k.wrapping_mul(17) + 3,
            }
        });
        let absorbed = execute_receipt_batch(&params, &genesis.state, &receipts).unwrap();
        let stmt = StepStmt {
            step_vk_digest: vk.step_vk_digest,
            genesis_state: genesis.state.root_bytes(),
            current_state: absorbed[BATCH_LANES - 1].tip.state.root_bytes(),
            height: 0,
            total_txs: BATCH_LANES as u64,
        };
        let words = synthesize_step_witness(&vk, &stmt, &genesis, &genesis, &receipts, None)
            .expect("genesis witness synthesis and check_witness");

        // Receipts that do not extend the chain are refused before any witness is built.
        let mut stale = receipts;
        stale[5].nullifier = stale[4].nullifier;
        assert_eq!(
            synthesize_step_witness(&vk, &stmt, &genesis, &genesis, &stale, None),
            Err(StepError::Receipt(ReceiptStepError::NullifierNotAscending(5)))
        );
        // A tip whose opening is not the preimage of its root is refused.
        let mut forged = genesis;
        forged.opening[ABSORB_NET_NEXT] = 1 << 40;
        forged.state.net = 1 << 40;
        assert_eq!(
            synthesize_step_witness(&vk, &stmt, &genesis, &forged, &receipts, None),
            Err(StepError::Receipt(ReceiptStepError::BadOpening))
        );
        assert_eq!(words.len(), vk.layout.words());
    }
}

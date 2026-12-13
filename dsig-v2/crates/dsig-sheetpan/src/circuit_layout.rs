//! Static `bit_vars = 26` segment map, slot allocator, and deterministic parent-transcript
//! recorder shared identically between `StepVk::build()` and `synthesize_step_witness()`.

use dsig_binfield::pcs::{BinCommitment, BinPcsParams, BinPcsProof, TreeOpening};
use dsig_binfield::merkle::bin_hash_node;
use dsig_binfield::{BinDigest, BinExt, BinTarget, GF2_64};
use dsig_field::keccak::Digest;
use dsig_keccak_gkr::{GkrProof, Variant};
use dsig_slab::self_shout::{SelfShoutCo, SelfShoutProof, ShoutDigitBase};
use dsig_slab::word_ops::{SimdWordAndProof, WordSystem};
use dsig_slab::{KeccakCo, Layout, SegId, SlabOpening};

use crate::bshout::{
    BinExtShoutProof, LABEL_BS_K, LABEL_BS_K_FIN, LABEL_BS_OH, LABEL_BS_OH_FIN, LABEL_BS_PROD,
    LABEL_BS_PROD_FIN, LABEL_BS_READ,
};
use crate::fft_gkr::{
    LABEL_R4FFT_CW_VAL, LABEL_R4FFT_FIN, LABEL_R4FFT_LAYER, Radix4FftGkrProof, Radix4FftGkrSpec,
    Radix4FftLayerProof,
};
use crate::gadgets::{
    EqTreeLayout, FinalMleLayout, Layer0BaseFoldLayout, Layer1BaseFoldLayout, SigmaLayout, SumcheckHighDegLayout,
};
use crate::keccak_gkr::{KECCAK_GKR_LAYERS, KeccakGkrLayout};
use crate::ring_frob_gkr::{
    LABEL_RF_LAYER, LABEL_RF_LAYER_FIN, LABEL_RF_SC0, LABEL_RF_SC0_FIN, LABEL_RF_W_EVAL,
    RF_I_VARS, RF_LAYER_WIRES, RingFrobGkrProof, RingFrobGkrSpec, RingFrobLayerProof,
};
use crate::receipt_step::receipt_slot_word_system;
use crate::stmt::{BATCH_LANE_VARS, BATCH_LANES, STEP_STMT_WORDS, StepStmt};
use crate::transcript_tape::{
    FramedPart, LABEL_REFILL_EVAL, RecordedTranscript, RefillEvalProof, SqueezeDstSpan,
    TranscriptRecorder,
};
use crate::unified::{
    LABEL_UNI_BE_FINALS, LABEL_UNI_BIND, LABEL_UNI_INNER, LABEL_UNI_OUTER, LABEL_UNI_PRIOR,
    LABEL_UNI_STMT, LABEL_UNI_VAL, LABEL_UNI_VK, LABEL_UNI_W_FINALS, UnifiedStepProof,
};
use crate::vm::SlotId;

/// Canonical Fiat-Shamir domain label for every flat `SpineStep` proof.
pub const STEP_PROTOCOL_LABEL: &[u8] = b"dsig-recursion/flat-spine-ivc/v1";

pub const STEP_BIT_VARS: usize = 28;
pub const STEP_WORD_VARS: usize = STEP_BIT_VARS - 6; // 22
pub const STEP_LOG_INV_RATE: usize = 3;
pub const STEP_FINAL_VARS: usize = 12;
pub const STEP_R4FFT_LAYERS: usize = STEP_FINAL_VARS / 2; // 6
pub const STEP_TOTAL_FOLDS: usize = STEP_WORD_VARS - STEP_FINAL_VARS; // 10
pub const STEP_D0: usize = STEP_WORD_VARS + STEP_LOG_INV_RATE; // 25
pub const STEP_D_FINAL: usize = STEP_FINAL_VARS + STEP_LOG_INV_RATE; // 15
pub const STEP_POW_BITS: u32 = 20;
pub const STEP_Q: usize = 116;
pub const CANOPY_DEPTH: usize = 8;
pub const CANOPY_LEAVES: usize = 1 << CANOPY_DEPTH; // 256
pub const STEP_HEIGHT0: usize = STEP_D0 - 6; // 19
pub const STEP_HEIGHT1: usize = STEP_HEIGHT0 - 4; // 15
pub const STEP_MERKLE0_LEVELS: usize = STEP_HEIGHT0 - CANOPY_DEPTH; // 11
pub const STEP_MERKLE1_LEVELS: usize = STEP_HEIGHT1 - CANOPY_DEPTH; // 7

pub const STEP_KECCAK_INSTANCES: usize = 16384;
pub const STEP_KECCAK_LOG_INSTANCES: usize = 14;
/// Rounds of a Keccak GKR layer's pack sum-check (`log_instances - 4`: sixteen instances a pack).
pub const KECCAK_PACK_ROUNDS: usize = STEP_KECCAK_LOG_INSTANCES - 4;
/// Rounds of the Keccak GKR's input reduction (`11` positions, `4` places).
pub const KECCAK_IN_ROUNDS: usize = 11 + 4;
/// `EvalVm` constants beyond the Deg-2 block's `192`, in `slot 7` of Gruen/Deg-3 monomial lanes
/// (a multiple of `2`: `P_PROG` hashes them `16` words a permutation).
pub const CONST_SLOT7_LANES: usize = 32;
/// Chain-free lanes ending the Deg-2 block, keeping it at the length its `slot 5, 6, 7` tenants
/// were sized against (the twelve `12`-lane wiring chains it held before the RMFE layers, less
/// the input reduction's `16`).
pub const DEG2_FREE_LANES: usize = KECCAK_GKR_LAYERS * 12 - (KECCAK_IN_ROUNDS + 1);

pub const STEP_CANOPY_LOG_K: usize = 18;
pub const STEP_CANOPY_D: usize = STEP_CANOPY_LOG_K / 2; // 9
pub const STEP_CANOPY_DV: usize = 4; // 2^4 = 16 >= 9
pub const STEP_CANOPY_LOG_N: usize = 12;
pub const STEP_CANOPY_VAL_BITS: usize = 6;
/// `canopy_q` (`4,096` queries): slots `0..16` packed in lanes `q in 0..STEP_Q` (`query = 16*q + s`),
/// tail slots `16, 17, 18` (`Canopy1` words `4, 5, 6`) at `256`-aligned bases `3328, 3584, 3840`!
pub const CANOPY_Q_TAIL_BASES: [usize; 3] = [13 * 256, 14 * 256, 15 * 256];

pub const STEP_BSHOUT_LOG_K: usize = 16;
pub const STEP_BSHOUT_D: usize = STEP_BSHOUT_LOG_K / 2; // 8
pub const STEP_BSHOUT_DV: usize = 3; // 2^3 = 8
pub const STEP_BSHOUT_LOG_N: usize = 17;
pub const STEP_BSHOUT_DYN_END: usize = STEP_Q; // 4-aligned

pub const STEP_NUM_PRIOR_CLAIMS: usize = 5; // batch(1) + keccak(2) + canopy(2)
pub const STEP_NUM_WORD_REGIONS: usize = 6; // keccak, words, wf_reg, cq_reg, cq_tail_reg, bshout_ind
pub const STEP_NUM_BINEXT_REGIONS: usize = 10; // fold0, alg_main, alg_aux, keccak_gkr (KA, KB), keccak_gkr_vm, canopy_vm, alg_vm1, alg_vm2, alg_vm3
pub const STEP_OUTER_VARS: usize = 27; // max(keccak: 6+6+15=27)
pub const STEP_MIN_LINK_DIMS: [usize; 3] = [8, 12, 5]; // shared (r_vars, l_vars, p_vars)

/// Planar codeword (`5 * 32,768 = 163,840` words) + Layer 0 & 1 Canopies + `[const_bytes || P_w || const_pool]`
/// inside `canopy` (`262,144` words), followed by `1,024` co-resident external `EvalVm` lanes (`3,072..4,096`).
pub const CANOPY0_ARENA_BASE: usize = 5 * (1 << STEP_D_FINAL); // 163,840 (multiple of 16)
pub const CANOPY1_ARENA_BASE: usize = CANOPY0_ARENA_BASE + CANOPY_LEAVES * 8; // 165,888 (multiple of 16)
pub const CANOPY_PROG_BASE: usize = CANOPY1_ARENA_BASE + CANOPY_LEAVES * 8; // 167,936 = 164 * 1024 (1024-aligned!)
pub const CANOPY_CONST_BLOCK_BITS: usize = 10; // `<= 1,024` words for deduplicated `ConstBytesTable`
pub const CANOPY_VM_BASE_LANE: usize = 3072; // word 196,608 .. 262,144 (`1,024` lanes!)
pub const CANOPY_VM_LANES: usize = 1024;

// `S_WORDS` (`2,048` lanes x `32` words = `65,536` words) fixed lane & word indices.
// Words `0..18`: `H_k` (`0..t_refill`, `t_refill <= 1,024`) + 8 control lanes (`1024..1032`).
// Words `18..32`: `SW_Q` (`0..208`), `SW_TRANSPOSE` (`208..656`), `SW_TW` (`656..864`).
// Words `33,280..40,768` (`wf_reg` `lane_vars=15, word_vars=1`): `18 * STEP_Q = 3,744` `(pos_cur, mask)` pairs!
pub const SW_Q_LANE_BASE: usize = 0; // lanes 0..208, words 18..32
pub const SW_W_RAW_Q: usize = 18;
pub const SW_W_POS0: usize = 19;
pub const SW_W_TOP0: usize = 20;
pub const SW_W_POS1: usize = 21;
pub const SW_W_OFF1: usize = 22;
pub const SW_W_TOP1: usize = 23;
pub const SW_W_QIDX: usize = 24;
pub const SW_W_QCARRY: usize = 25;
pub const SW_W_FIB_ADDR: usize = 26;
pub const SW_W_TW0_BASE: usize = 27;
pub const SW_W_POS0_SH: usize = 28; // words 28..32: `pos0 << (63 - b)` for `b in 0..4` (`Sar(63)` -> mask_b!)

pub const SW_TRANSPOSE_BASE: usize = STEP_Q; // 7 * 64 = 448 lanes (208..656), words 18..28
pub const SW_TW_LANE_BASE: usize = SW_TRANSPOSE_BASE + 7 * 64; // 208 lanes (656..864), words 18..31
pub const SW_W_TW0_SUB: usize = 18; // 18..26 (8 words)
pub const SW_W_TW5_POS0: usize = 26;
pub const SW_W_TW5_T0: usize = 27;
pub const SW_W_TW5_T1: usize = 28;
pub const SW_W_TW5_T2: usize = 29;
pub const SW_W_TW5_ALIGNED: usize = 30;
/// `STEP_Q` lanes after the twiddle lanes computing `L_q = point(22, p >> 12)` (`p = pos0 >> 4` the
/// query's final-domain point) from the bits `16..19` of `pos0`: words `18..21` hold
/// `pos0 << (63 - b)`, `21, 22` two masked basis words, `23` `L_q`.
pub const SW_L_LANE_BASE: usize = SW_TW_LANE_BASE + STEP_Q;
pub const SW_W_L_SH: usize = 18;
pub const SW_W_L_T0: usize = 21;
pub const SW_W_L_T1: usize = 22;
pub const SW_W_L: usize = 23;

// Control-plane lanes (`1024..1032`, using ONLY words `0..18`, safely above `t_refill <= 1024`!).
pub const SW_CTRL_LANE: usize = 1024;
pub const SW_PVK_IN_LANE: usize = 1025; // words 0..13 = P_VK Keccak input
pub const SW_DIGESTS_LANE: usize = 1026; // words 0..7 spec_digest_wit, 7..14 prog_digest
pub const SW_ROOTS_LANE: usize = 1027; // words 0..7 parent_root0, 7..14 parent_inner_root0
pub const SW_PARENT_WORDS_LANE: usize = 1028; // words 0..17 = parent_stmt.to_words()
pub const SW_SELF_WORDS_LANE: usize = 1029; // words 0..17 = self_stmt.to_words() (pinned by dynamic_positions!)
pub const SW_PARENT_BYTES_LANE: usize = 1030; // words 0..17 = parent_stmt.to_bytes() (130 bytes)
pub const SW_TAIL_LANE: usize = 1031; // words 0..17 = tail_block

/// Starting lane of `18 * STEP_Q = 3,744` `(pos_cur, mask)` pairs in `wf_reg` (`lane_vars = 15, word_vars = 1`):
/// `65 * 256 = 16,640` (`256`-aligned; word offset `33,280 = 1,040 * 32 .. 40,768 <= 65,536`).
pub const WF_PAIR_BASE: usize = 65 * 256; // 16,640

// Words inside `SW_CTRL_LANE` (`1024`):
pub const CTRL_PREV_STATE: usize = 0; // 0..4
pub const CTRL_OR1: usize = 4;
pub const CTRL_OR2: usize = 5;
pub const CTRL_OR4: usize = 6;
pub const CTRL_OR8: usize = 7;
pub const CTRL_OR16: usize = 8;
pub const CTRL_OR32: usize = 9;
pub const CTRL_NZ_MASK: usize = 10;
pub const CTRL_NZ_BIT: usize = 11;
pub const CTRL_BASE_MASK: usize = 12;
pub const CTRL_H_CARRY: usize = 13;
pub const CTRL_TX_CARRY: usize = 14;
pub const CTRL_POW_NONCE: usize = 15;
pub const CTRL_POW_SQZ: usize = 16;
pub const CTRL_ZERO_WORD: usize = 17; // pinned to 0 (used by P_PROG / zero-cap links)

// `alg_aux` fixed placements (`4,096` lanes, `vars = 24`, `lane_vars = 12`).
pub const AUX_FINAL_MLE_COEFFS: usize = 0; // 0..512 (4,096 coeffs)
pub const AUX_FINAL_MLE_FOLD: usize = 512; // 512..1026
pub const AUX_BSHOUT_PROD_BASE: usize = 1056; // 160 lanes (1056..1216, 32-aligned, deg=9)
pub const AUX_CANOPY_PROD_BASE: usize = 1216; // 224 lanes (1216..1440, 32-aligned, deg=10)
pub const AUX_RING_FROB_BASE: usize = 1472; // 256 lanes (1472..1728, 64-aligned)
pub const AUX_ZPK_BASE: usize = 1792; // 128 lanes (1792..1920, 128-aligned)
pub const AUX_EQ_A_LO_BASE: usize = 1920; // 128 lanes (1920..2048, 128-aligned)
pub const AUX_SIGMA_BASE: usize = 2048; // 65 lanes (2048..2113)
pub const AUX_VM_BASE: usize = 2176; // 1,920 external VM lanes (2176..4096, multiple of 8!)
pub const AUX_VM_LANES: usize = 1920;

// `keccak_gkr` (`vars = 23`, `32` lanes of `512` slots = `2,048` eqv 8-slot lanes): `KeccakGkrLayout`'s
// two regions use `512`-slot lanes `0..12` and `16..30` (eqv `0..768`, `1,024..1,920`); the
// co-resident `keccak_gkr_vm` uses eqv 8-slot lanes `768..1024` (`512`-slot lanes `12..16`).
pub const KG_VM_BASE_LANE: usize = 768;
pub const KG_VM_LANES: usize = 256;

// `fold0` (`vars = 24`, `4,096` lanes): `Layer0BaseFold` uses `18 * STEP_Q + 2` lanes, the
// external `Dot2` VM bank the `768` lanes above `FOLD0_VM_BASE`.
pub const FOLD0_VM_BASE: usize = (18 * STEP_Q + 2).next_multiple_of(8);
pub const FOLD0_VM_LANES: usize = 768;

/// Bundle of one parent `SpineStep` proof plus untrusted Top-8 Merkle canopy hints.
#[derive(Clone, Debug)]
pub struct ParentProofInput {
    pub stmt: StepStmt,
    pub opening: SlabOpening,
    pub batch: SimdWordAndProof,
    pub keccak: GkrProof,
    pub canopy: SelfShoutProof,
    pub unified: UnifiedStepProof,
    /// Untrusted depth-`CANOPY_DEPTH` (`256` digests each) canopy nodes for Stage 0 and Stage 1.
    pub canopies: [Vec<BinDigest>; 2],
}

/// Segment IDs of the fixed `bit_vars = 26` `SpineStep` layout (`16,368 / 16,384` eqv lanes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepSegs {
    pub keccak: SegId,
    pub alg_main: SegId,
    pub fold0: SegId,
    pub alg_aux: SegId,
    pub keccak_gkr: SegId,
    pub canopy: SegId,
    pub words: SegId,
    pub bshout_ind: SegId,
    pub canopy_q: SegId,
    pub alg_vm1: SegId,
    pub alg_vm2: SegId,
    pub alg_vm3: SegId,
    pub batch: SegId,
}

/// Build the canonical `bit_vars = 28` `SpineStep` [`Layout`] and [`StepSegs`].
pub fn build_step_layout() -> (Layout, StepSegs) {
    let layout = Layout::new(&[
        ("keccak", 26),
        ("alg_main", 25),
        ("alg_vm1", 25),
        ("alg_vm2", 24),
        ("alg_vm3", 24),
        ("fold0", 24),
        ("canopy", 24),
        ("alg_aux", 24),
        ("bshout_ind", 23),
        ("words", 22),
        ("keccak_gkr", 23),
        ("canopy_q", 19),
        ("batch", 18),
    ])
    .expect("canonical bit_vars = 28 step layout");
    assert_eq!(layout.bit_vars(), STEP_BIT_VARS);
    let segs = StepSegs {
        keccak: layout.id("keccak").unwrap(),
        alg_main: layout.id("alg_main").unwrap(),
        fold0: layout.id("fold0").unwrap(),
        alg_aux: layout.id("alg_aux").unwrap(),
        keccak_gkr: layout.id("keccak_gkr").unwrap(),
        canopy: layout.id("canopy").unwrap(),
        words: layout.id("words").unwrap(),
        bshout_ind: layout.id("bshout_ind").unwrap(),
        canopy_q: layout.id("canopy_q").unwrap(),
        alg_vm1: layout.id("alg_vm1").unwrap(),
        alg_vm2: layout.id("alg_vm2").unwrap(),
        alg_vm3: layout.id("alg_vm3").unwrap(),
        batch: layout.id("batch").unwrap(),
    };
    (layout, segs)
}

/// Canonical `BinPcsParams` for `SpineStep` (`bit_vars = 28, log_inv_rate = 3, schedule = [6, 4], final_vars = 12, Classical128, pow_bits = 20`).
pub fn build_step_pcs_params() -> BinPcsParams {
    let p = BinPcsParams::new_with_schedule(
        STEP_BIT_VARS,
        STEP_LOG_INV_RATE,
        vec![6, 4],
        STEP_FINAL_VARS,
        BinTarget::Classical128,
        STEP_POW_BITS,
    )
    .expect("canonical step BinPcsParams");
    assert_eq!(p.queries, STEP_Q);
    p
}

/// Starting lanes of every `SumcheckChain` inside `alg_main`.
#[derive(Clone, Debug)]
pub struct SumcheckMap {
    // Deg-2 `[c0, c2]` block (`slots 5, 6, 7` free).
    pub deg2_start: usize,
    pub batch_inner: usize,
    /// The Keccak GKR's input reduction (`11` position then `4` place rounds).
    pub keccak_in: usize,
    pub bshout_k: usize,
    pub rf_sc0: usize,
    pub uni_inner: usize,
    /// The opening's one sum-check (`STEP_WORD_VARS` rounds); its first `STEP_TOTAL_FOLDS`
    /// challenges are the fold challenges.
    pub pcs_ring_sc: usize,
    /// Lanes past the last chain (zeros under the rows): their `slots 5, 6, 7` hold constants,
    /// assert targets and `EqTree` tables.
    pub deg2_free: usize,
    pub deg2_end: usize,

    // Deg-2 Lagrange `[p0, p2]` block (`1,040..1,077`, `37` lanes, `slot 7` free).
    pub deg2_lag_start: usize,
    pub ss_k: usize,
    pub ss_lin: usize,
    pub deg2_lag_end: usize,

    // Gruen `[c1, c2]` block (`slot 7` free): the Keccak GKR layers' pack sum-checks.
    pub gruen_start: usize,
    pub keccak_pack: [usize; KECCAK_GKR_LAYERS],
    pub gruen_end: usize,

    // Deg-3 monomial `[c0, c2, c3]` block right after it (`slot 7` free): the layers' position sum-checks.
    pub deg3m_start: usize,
    pub keccak_pos: [usize; KECCAK_GKR_LAYERS],
    pub deg3m_end: usize,

    // Deg-3 `[p0, p2, p3]` block (`1,377..1,503`, `126` lanes).
    pub deg3_start: usize,
    pub batch_outer: usize,
    pub ss_oh: usize,
    pub uni_outer: usize,
    pub bshout_oh: usize,
    pub rf_layers: [usize; 5],
    pub deg3_end: usize,

    // Deg-4 monomial Horner `[c0, c2, c3, c4]` block (`1,503..1,543`, `40` lanes, `t3` in `slot 7` of Deg-2!).
    pub deg4_start: usize,
    pub r4fft_layers: [usize; STEP_R4FFT_LAYERS],
    pub deg4_end: usize,
}

impl SumcheckMap {
    pub fn build() -> Self {
        let mut cur = StepGadgets::layer1_layout().end_lane();
        let deg2_start = cur;
        fn take(cur: &mut usize, n: usize) -> usize {
            let s = *cur;
            *cur += n + 1;
            s
        }
        let batch_inner = take(&mut cur, 12);
        let keccak_in = take(&mut cur, KECCAK_IN_ROUNDS);
        let bshout_k = take(&mut cur, STEP_BSHOUT_LOG_K);
        let rf_sc0 = take(&mut cur, RF_I_VARS);
        let uni_inner = take(&mut cur, STEP_BIT_VARS);
        let pcs_ring_sc = take(&mut cur, STEP_WORD_VARS);
        let deg2_free = cur;
        cur += DEG2_FREE_LANES;
        let deg2_end = cur;

        let deg2_lag_start = cur;
        let ss_k = take(&mut cur, STEP_CANOPY_LOG_K);
        let ss_lin = take(&mut cur, 7 + STEP_CANOPY_LOG_N);
        let deg2_lag_end = cur;

        let gruen_start = cur;
        let keccak_pack = core::array::from_fn(|_| take(&mut cur, KECCAK_PACK_ROUNDS));
        let gruen_end = cur;

        let deg3m_start = cur;
        let keccak_pos = core::array::from_fn(|_| take(&mut cur, 11));
        let deg3m_end = cur;

        let deg3_start = cur;
        let batch_outer = take(&mut cur, 17);
        let ss_oh = take(&mut cur, STEP_CANOPY_DV + STEP_CANOPY_LOG_N);
        let uni_outer = take(&mut cur, STEP_OUTER_VARS);
        let bshout_oh = take(&mut cur, STEP_BSHOUT_DV + STEP_BSHOUT_LOG_N);
        let rf_layers = core::array::from_fn(|_| take(&mut cur, RF_I_VARS));
        let deg3_end = cur;

        let deg4_start = cur;
        let r4fft_layers = core::array::from_fn(|l| take(&mut cur, STEP_D_FINAL - 2 * l - 2));
        let deg4_end = cur;

        Self {
            deg2_start,
            batch_inner,
            keccak_in,
            bshout_k,
            rf_sc0,
            uni_inner,
            pcs_ring_sc,
            deg2_free,
            deg2_end,
            deg2_lag_start,
            ss_k,
            ss_lin,
            deg2_lag_end,
            gruen_start,
            keccak_pack,
            gruen_end,
            deg3m_start,
            keccak_pos,
            deg3m_end,
            deg3_start,
            batch_outer,
            ss_oh,
            uni_outer,
            bshout_oh,
            rf_layers,
            deg3_end,
            deg4_start,
            r4fft_layers,
            deg4_end,
        }
    }

    #[inline]
    pub fn slot_of(lane: usize, slot: usize) -> SlotId {
        ((lane << 3) | slot) as SlotId
    }

    #[inline]
    pub fn deg2_init(start: usize) -> SlotId {
        Self::slot_of(start, 0)
    }

    #[inline]
    pub fn deg2_final(start: usize, rounds: usize) -> SlotId {
        Self::slot_of(start + rounds, 0)
    }

    #[inline]
    pub fn deg2_chals(start: usize, rounds: usize) -> Vec<SlotId> {
        (0..rounds).map(|k| Self::slot_of(start + k, 3)).collect()
    }

    #[inline]
    pub fn gruen_chals(start: usize, rounds: usize) -> Vec<SlotId> {
        (0..rounds).map(|k| Self::slot_of(start + k, 4)).collect()
    }

    #[inline]
    pub fn deg3m_chals(start: usize, rounds: usize) -> Vec<SlotId> {
        (0..rounds).map(|k| Self::slot_of(start + k, 4)).collect()
    }

    #[inline]
    pub fn deg3_chals(start: usize, rounds: usize) -> Vec<SlotId> {
        (0..rounds).map(|k| Self::slot_of(start + k, 4)).collect()
    }

    #[inline]
    pub fn deg4_chals(start: usize, rounds: usize) -> Vec<SlotId> {
        (0..rounds).map(|k| Self::slot_of(start + k, 5)).collect()
    }
}

/// Arena `SlotId` map inside `alg_main` for every parent proof scalar, copied gadget output,
/// and squeezed non-sumcheck challenge.
#[derive(Clone, Debug)]
pub struct ParentSlots {
    pub sc: SumcheckMap,

    // Free-slot allocations inside `alg_main` Deg-2 (`801..1,040`) and Gruen (`1,077..1,377`) blocks.
    pub const_slots: Vec<SlotId>,
    /// First lane of the `const_slots` in `slot 7` (after the `192` in the Deg-2 block).
    pub const_slot7_lane_start: usize,
    pub assert_ranges: Vec<(usize, usize, usize)>, // `(lane_start, lane_count, slot_idx)`
    pub z_pow_lane_start: usize, // 136 lanes in `slot 6` (`Z_POW[0..136] = zeta^0..zeta^135`)
    pub nz_bit_lane: usize,
    pub nz_bit_slot: usize,
    pub re_eta_loc: (usize, usize),
    pub re_rho_kl_locs: Vec<(usize, usize)>,
    pub re_c_pad_sum_loc: (usize, usize),
    pub re_w_out_refill_loc: (usize, usize),
    pub re_w_a_sum_loc: (usize, usize),
    pub parent_stmt_ext_lane_start: usize, // `17` lanes in `slot 7` (`GF2_64(parent_stmt.to_words()[0..17])`)
    pub parent_stmt_ext_slots: [SlotId; STEP_STMT_WORDS],
    pub r4fft_t3_slot7_base: usize, // contiguous `39`-lane `t3` scratch in `slot 7` of Deg-2!
    pub dyn_fiber_lane_start: usize, // `200` lanes in `slot 7` of Gruen

    // Gadget mirrors & scalar proof inputs in `alg_main` (`1,543 .. scalar_end_lane`).
    pub lane_evals_lane_start: usize, // 8 lanes (`64` consecutive slots)
    pub batch_finals: [SlotId; 3],
    pub batch_seg_val: SlotId,

    pub keccak_top: SlotId,
    pub keccak_below: SlotId,
    /// Mirrors of `KeccakGkrLayout`'s boundary slots, checked by the `EvalVm`: the top claim's `mu`
    /// (`eq` of the top point's places) and value (with its `iota`), the top layer's `F`, the last
    /// layer's `mu` and the input reduction's factor `F_in = mu~(rho) * below`.
    pub kg_top_mu: [SlotId; 16],
    pub kg_top_value: SlotId,
    pub kg_top_f: SlotId,
    pub kg_last_mu: [SlotId; 16],
    pub kg_f_in: SlotId,

    pub ss_read: SlotId,
    pub ss_t_val: SlotId,
    pub ss_e_val: SlotId,
    pub ss_prod_final_eval: SlotId,
    pub ss_prod_r_i: Vec<SlotId>,
    pub ss_prod_finals: [SlotId; STEP_CANOPY_D],
    pub ss_oh_finals: [SlotId; 6],
    pub ss_value: SlotId,

    pub uni_word_finals: [[SlotId; 3]; STEP_NUM_WORD_REGIONS],
    pub uni_be_finals: [[SlotId; 3]; STEP_NUM_BINEXT_REGIONS],
    pub bs_read: SlotId,
    pub bs_t_val: SlotId,
    pub bs_e_val: SlotId,
    pub bs_prod_final_eval: SlotId,
    pub bs_prod_r_i: Vec<SlotId>,
    pub bs_prod_finals: [SlotId; STEP_BSHOUT_D],
    pub bs_oh_finals: [SlotId; 6],
    pub rf_w_eval: SlotId,
    pub rf_c_val: SlotId,
    pub rf_p_val: SlotId,
    pub rf_t_tab: [SlotId; 5],
    pub rf_s_res: [SlotId; 5],
    pub rf_layer_finals: Vec<Vec<SlotId>>, // lens 2, 3, 5, 10, 20
    pub r4fft_cw_val: SlotId,
    pub r4fft_layer_finals: [[SlotId; 4]; STEP_R4FFT_LAYERS],
    /// Parent proof's `RefillEvalProof` inputs (distinct from THIS step's `re_*_loc` witness slots!).
    pub par_re_eta: SlotId,
    pub par_re_rho_kl: Vec<SlotId>,
    pub par_re_c_pad_sum: SlotId,
    pub par_re_w_out_refill: SlotId,
    pub par_re_w_a_sum: SlotId,
    pub uni_table_val: SlotId,

    pub pcs_sigma_mirror: SlotId,
    pub pcs_final_mle_mirror: SlotId,
    pub pcs_w_eval_mirror: SlotId,
    pub pcs_rf_f_alpha_mirror: SlotId,
    pub pcs_rf_t_tab_mirror: [SlotId; 5],
    /// Per fold round of the opening's sum-check: the sent `c0` (the chain's `slot 1` holds
    /// `c0 + beta (e0 + alpha e1)`), the sent `(e0, e1)` (contiguous, absorbed whole) and the
    /// squeezed `beta`.
    pub pcs_fold_c0: Vec<SlotId>,
    pub pcs_fold_terms: Vec<SlotId>,
    pub pcs_fold_beta: Vec<SlotId>,

    // Squeezed non-sumcheck challenges in `alg_main` (all packed contiguously from `chal_slot_start`!).
    pub chal_slot_start: SlotId,
    pub batch_tau_j: Vec<SlotId>,
    pub batch_tau_i: Vec<SlotId>,
    pub batch_tau_l: Vec<SlotId>,
    pub batch_gamma: SlotId,

    pub keccak_r0: Vec<SlotId>, // 25

    pub ss_tau_j: Vec<SlotId>, // 6
    pub ss_tau_i: Vec<SlotId>, // 12
    pub ss_tau_m: Vec<SlotId>, // 3
    pub ss_tau_i2: Vec<SlotId>, // 12
    pub ss_beta: SlotId,
    pub ss_gamma: SlotId,

    pub uni_tau_outer: Vec<SlotId>, // 26
    pub uni_alpha_outer: SlotId,
    pub bs_tau_i: Vec<SlotId>, // 13
    pub bs_tau_m: Vec<SlotId>, // 3
    pub bs_tau_i2: Vec<SlotId>, // 13
    pub bs_beta: SlotId,
    pub bs_gamma_ind: SlotId,
    pub rf_layer_gammas: [SlotId; 4],
    pub rf_beta_f: SlotId,
    pub rf_beta_rf: SlotId,
    pub r4fft_r0: Vec<SlotId>, // 13
    pub r4fft_betas: [[SlotId; 2]; STEP_R4FFT_LAYERS],
    pub re_beta_re: SlotId,
    pub uni_alpha_in: SlotId,
    pub uni_gamma_w: SlotId,
    pub uni_gamma_be: SlotId,
    pub uni_tail_bit: Vec<SlotId>, // 9
    pub uni_tail_slot: Vec<SlotId>, // 3
    pub uni_tail_lane: Vec<SlotId>, // 11
    pub uni_tau_b: Vec<SlotId>, // 6
    pub uni_tau_r: Vec<SlotId>, // 9
    pub uni_tau_l: Vec<SlotId>, // 10
    pub uni_tau_p: Vec<SlotId>, // 5
    pub uni_beta_t: SlotId,
    pub uni_beta_f: SlotId,
    pub uni_tr_zeta: SlotId,
    pub uni_tr_eta: SlotId,
    pub uni_tr_refill_scale: SlotId,
    pub uni_sqz_zeta: SlotId,

    pub pcs_eta: SlotId,
    pub pcs_alpha: SlotId,

    /// Next free `alg_main` lane after all scalar & challenge slots.
    pub next_free_lane: usize,

    // Compact `EqTreeLayout` gadgets inside `alg_main` (zero `bshout` queries, zero `Mul2` ops!).
    pub eq_be_ri: EqTreeLayout, // `r_outer[0..9]` (`512` entries)
    pub eq_kg_slot: EqTreeLayout, // `uni_rho[9..18]` (`512` entries for `keccak_gkr` `slot_vars = 9`!)
    pub eq_word_ri: EqTreeLayout, // `r_outer[6..14]` (`256` entries)
    pub eq_rho_kl_lo: EqTreeLayout, // `uni_inner rho[11..17]` (`64` entries for `EQ_A_LO`!)
    pub vm_lane_start: usize,
}

impl ParentSlots {
    pub fn build() -> Self {
        let sc = SumcheckMap::build();

        // Free slots on Deg-2 `[c0, c2]` lanes `sc.deg2_start .. sc.deg2_end` (`245` lanes):
        // - `const_slots` (`192 + CONST_SLOT7_LANES`): `slot 5` of `d0 .. d0 + 128` (`128`) + `slot 6` of
        //   `d0 .. d0 + 64` (`64`), and (below) `slot 7` of `CONST_SLOT7_LANES` Gruen/Deg-3 monomial lanes.
        let d0 = sc.deg2_start;
        let mut const_slots = Vec::with_capacity(192);
        for l in d0..d0 + 128 {
            const_slots.push(SumcheckMap::slot_of(l, 5));
        }
        for l in d0..d0 + 64 {
            const_slots.push(SumcheckMap::slot_of(l, 6));
        }
        // - `Z_POW[0..136]` in `slot 6` of `d0 + 64 .. d0 + 200`, `nz_bit` at `(d0 + 200, 6)`.
        let z_pow_lane_start = d0 + 64;
        let nz_bit_lane = z_pow_lane_start + 136;
        let nz_bit_slot = 6;
        // - `RefillEval` scalars in `slot 6` of `nz_bit_lane + 1 .. + 1 + (4 + STEP_KECCAK_LOG_INSTANCES)`.
        let re_eta_loc = (nz_bit_lane + 1, 6);
        let re_rho_kl_locs: Vec<(usize, usize)> =
            (0..STEP_KECCAK_LOG_INSTANCES).map(|i| (nz_bit_lane + 2 + i, 6)).collect();
        let re_tail = nz_bit_lane + 2 + STEP_KECCAK_LOG_INSTANCES;
        let re_c_pad_sum_loc = (re_tail, 6);
        let re_w_out_refill_loc = (re_tail + 1, 6);
        let re_w_a_sum_loc = (re_tail + 2, 6);
        let s6_assert_start = re_tail + 3;
        assert!(s6_assert_start <= sc.deg2_end, "Deg-2 slot 6 overflow: {s6_assert_start} > {}", sc.deg2_end);
        // - `assert_ranges`: `slot 5` of `d0 + 128 .. sc.deg2_end` + `slot 6` of `s6_assert_start .. sc.deg2_end`.
        let assert_ranges = vec![
            (d0 + 128, sc.deg2_end - (d0 + 128), 5),
            (s6_assert_start, sc.deg2_end - s6_assert_start, 6),
        ];

        let dyn_fiber_lane_start = sc.gruen_start; // `STEP_Q` lanes in `slot 7`!

        // Scalar proof inputs starting at `1,543`:
        let lane_evals_lane_start = sc.deg4_end; // `1,543..1,551` (`64` slots)
        let mut cur_slot: usize = (lane_evals_lane_start + 8) * 8;
        fn alloc1(cur: &mut usize) -> SlotId {
            let s = *cur as SlotId;
            *cur += 1;
            s
        }
        fn alloc_n(cur: &mut usize, n: usize) -> Vec<SlotId> {
            let out: Vec<SlotId> = (*cur..*cur + n).map(|s| s as SlotId).collect();
            *cur += n;
            out
        }

        let batch_finals = [alloc1(&mut cur_slot), alloc1(&mut cur_slot), alloc1(&mut cur_slot)];
        let batch_seg_val = alloc1(&mut cur_slot);

        let keccak_top = alloc1(&mut cur_slot);
        let keccak_below = alloc1(&mut cur_slot);
        let kg_top_mu: [SlotId; 16] = alloc_n(&mut cur_slot, 16).try_into().unwrap();
        let kg_top_value = alloc1(&mut cur_slot);
        let kg_top_f = alloc1(&mut cur_slot);
        let kg_last_mu: [SlotId; 16] = alloc_n(&mut cur_slot, 16).try_into().unwrap();
        let kg_f_in = alloc1(&mut cur_slot);

        let ss_read = alloc1(&mut cur_slot);
        let ss_t_val = alloc1(&mut cur_slot);
        let ss_e_val = alloc1(&mut cur_slot);
        let ss_prod_final_eval = alloc1(&mut cur_slot);
        let ss_prod_r_i = alloc_n(&mut cur_slot, STEP_CANOPY_LOG_N);
        let ss_prod_finals: [SlotId; STEP_CANOPY_D] = alloc_n(&mut cur_slot, STEP_CANOPY_D).try_into().unwrap();
        let ss_oh_finals: [SlotId; 6] = alloc_n(&mut cur_slot, 6).try_into().unwrap();
        let ss_value = alloc1(&mut cur_slot);

        let uni_word_finals = core::array::from_fn(|_| [alloc1(&mut cur_slot), alloc1(&mut cur_slot), alloc1(&mut cur_slot)]);
        let uni_be_finals = core::array::from_fn(|_| [alloc1(&mut cur_slot), alloc1(&mut cur_slot), alloc1(&mut cur_slot)]);
        let bs_read = alloc1(&mut cur_slot);
        let bs_t_val = alloc1(&mut cur_slot);
        let bs_e_val = alloc1(&mut cur_slot);
        let bs_prod_final_eval = alloc1(&mut cur_slot);
        let bs_prod_r_i = alloc_n(&mut cur_slot, STEP_BSHOUT_LOG_N);
        let bs_prod_finals: [SlotId; STEP_BSHOUT_D] = alloc_n(&mut cur_slot, STEP_BSHOUT_D).try_into().unwrap();
        let bs_oh_finals: [SlotId; 6] = alloc_n(&mut cur_slot, 6).try_into().unwrap();

        let rf_w_eval = alloc1(&mut cur_slot);
        let rf_c_val = alloc1(&mut cur_slot);
        let rf_p_val = alloc1(&mut cur_slot);
        let rf_t_tab: [SlotId; 5] = alloc_n(&mut cur_slot, 5).try_into().unwrap();
        let rf_s_res: [SlotId; 5] = alloc_n(&mut cur_slot, 5).try_into().unwrap();
        let rf_layer_finals: Vec<Vec<SlotId>> = (0..5).map(|d| alloc_n(&mut cur_slot, RF_LAYER_WIRES[d + 1])).collect();

        let r4fft_cw_val = alloc1(&mut cur_slot);
        let r4fft_layer_finals = core::array::from_fn(|_| [alloc1(&mut cur_slot), alloc1(&mut cur_slot), alloc1(&mut cur_slot), alloc1(&mut cur_slot)]);
        let par_re_eta = alloc1(&mut cur_slot);
        let par_re_rho_kl = alloc_n(&mut cur_slot, STEP_KECCAK_LOG_INSTANCES);
        let par_re_c_pad_sum = alloc1(&mut cur_slot);
        let par_re_w_out_refill = alloc1(&mut cur_slot);
        let par_re_w_a_sum = alloc1(&mut cur_slot);
        let uni_table_val = alloc1(&mut cur_slot);

        let pcs_sigma_mirror = alloc1(&mut cur_slot);
        let pcs_final_mle_mirror = alloc1(&mut cur_slot);
        let pcs_w_eval_mirror = alloc1(&mut cur_slot);
        let pcs_rf_f_alpha_mirror = alloc1(&mut cur_slot);
        let pcs_rf_t_tab_mirror: [SlotId; 5] = alloc_n(&mut cur_slot, 5).try_into().unwrap();
        let pcs_fold_c0 = alloc_n(&mut cur_slot, STEP_TOTAL_FOLDS);
        let pcs_fold_terms = alloc_n(&mut cur_slot, 2 * STEP_TOTAL_FOLDS);

        // Align squeezed challenges to an 8-slot lane boundary.
        cur_slot = cur_slot.next_multiple_of(8);
        let chal_slot_start = cur_slot as SlotId;

        let batch_tau_j = alloc_n(&mut cur_slot, 6);
        let batch_tau_i = alloc_n(&mut cur_slot, 5);
        let batch_tau_l = alloc_n(&mut cur_slot, BATCH_LANE_VARS);
        let batch_gamma = alloc1(&mut cur_slot);

        let keccak_r0 = alloc_n(&mut cur_slot, 11 + STEP_KECCAK_LOG_INSTANCES);

        let ss_tau_j = alloc_n(&mut cur_slot, STEP_CANOPY_VAL_BITS);
        let ss_tau_i = alloc_n(&mut cur_slot, STEP_CANOPY_LOG_N);
        let ss_tau_m = alloc_n(&mut cur_slot, STEP_CANOPY_DV);
        let ss_tau_i2 = alloc_n(&mut cur_slot, STEP_CANOPY_LOG_N);
        let ss_beta = alloc1(&mut cur_slot);
        let ss_gamma = alloc1(&mut cur_slot);

        let uni_tau_outer = alloc_n(&mut cur_slot, STEP_OUTER_VARS);
        let uni_alpha_outer = alloc1(&mut cur_slot);
        let bs_tau_i = alloc_n(&mut cur_slot, STEP_BSHOUT_LOG_N);
        let bs_tau_m = alloc_n(&mut cur_slot, STEP_BSHOUT_DV);
        let bs_tau_i2 = alloc_n(&mut cur_slot, STEP_BSHOUT_LOG_N);
        let bs_beta = alloc1(&mut cur_slot);
        let bs_gamma_ind = alloc1(&mut cur_slot);
        let rf_layer_gammas = core::array::from_fn(|_| alloc1(&mut cur_slot));
        let rf_beta_f = alloc1(&mut cur_slot);
        let rf_beta_rf = alloc1(&mut cur_slot);
        let r4fft_r0 = alloc_n(&mut cur_slot, STEP_D_FINAL);
        let r4fft_betas = core::array::from_fn(|_| [alloc1(&mut cur_slot), alloc1(&mut cur_slot)]);
        let re_beta_re = alloc1(&mut cur_slot);
        let uni_alpha_in = alloc1(&mut cur_slot);
        let uni_gamma_w = alloc1(&mut cur_slot);
        let uni_gamma_be = alloc1(&mut cur_slot);
        let uni_tail_bit = alloc_n(&mut cur_slot, 9);
        let uni_tail_slot = alloc_n(&mut cur_slot, 9); // max(slot_vars) = 9 for `keccak_gkr`!
        let uni_tail_lane = alloc_n(&mut cur_slot, 13); // max(lane_vars) = 13 for `alg_main` / `alg_vm1`!
        let uni_tau_b = alloc_n(&mut cur_slot, 6);
        let uni_tau_r = alloc_n(&mut cur_slot, STEP_MIN_LINK_DIMS[0]);
        let uni_tau_l = alloc_n(&mut cur_slot, STEP_MIN_LINK_DIMS[1]);
        let uni_tau_p = alloc_n(&mut cur_slot, STEP_MIN_LINK_DIMS[2]);
        let uni_beta_t = alloc1(&mut cur_slot);
        let uni_beta_f = alloc1(&mut cur_slot);
        let uni_tr_zeta = alloc1(&mut cur_slot);
        let uni_tr_eta = alloc1(&mut cur_slot);
        let uni_tr_refill_scale = alloc1(&mut cur_slot);
        let uni_sqz_zeta = alloc1(&mut cur_slot);

        let pcs_eta = alloc1(&mut cur_slot);
        let pcs_alpha = alloc1(&mut cur_slot);
        let pcs_fold_beta = alloc_n(&mut cur_slot, STEP_TOTAL_FOLDS);

        let next_free_lane = cur_slot.div_ceil(8);
        assert!(next_free_lane <= 1760, "scalar+chal overflow: {next_free_lane}");

        // Place `EqTreeLayout`s (`eq_be_ri`, `eq_word_ri`, `eq_rho_kl_lo`) + `parent_stmt_ext` + `r4fft_t3`
        // in free `slot 7` of Deg-2, and `eq_kg_slot` in free `slot 7` of the Gruen and Deg-3 monomial blocks
        // (contiguous) after the dynamic fibers.
        let mut s7_cur = sc.deg2_start;
        let eq_be_ri = EqTreeLayout { base_lane: next_free_lane, vars: 9, hi_slot7_base: s7_cur };
        s7_cur += eq_be_ri.hi_slot7_lanes_used(); // +72 -> 873
        let l_after_be = next_free_lane + eq_be_ri.total_lanes();

        let eq_kg_slot = EqTreeLayout {
            base_lane: l_after_be,
            vars: 9,
            hi_slot7_base: dyn_fiber_lane_start + STEP_Q,
        };
        assert_eq!(sc.gruen_end, sc.deg3m_start);
        assert!(eq_kg_slot.hi_slot7_base + eq_kg_slot.hi_slot7_lanes_used() <= sc.deg3m_end);
        // `CONST_SLOT7_LANES` more `const_slots` in the free `slot 7`s after it.
        let const_slot7_lane_start = eq_kg_slot.hi_slot7_base + eq_kg_slot.hi_slot7_lanes_used();
        assert!(const_slot7_lane_start + CONST_SLOT7_LANES <= sc.deg3m_end);
        let mut const_slots = const_slots;
        for l in const_slot7_lane_start..const_slot7_lane_start + CONST_SLOT7_LANES {
            const_slots.push(SumcheckMap::slot_of(l, 7));
        }
        let l_after_kg = l_after_be + eq_kg_slot.total_lanes();

        let eq_word_ri = EqTreeLayout { base_lane: l_after_kg, vars: 8, hi_slot7_base: s7_cur };
        s7_cur += eq_word_ri.hi_slot7_lanes_used(); // +40 -> 913
        let l_after_w = l_after_kg + eq_word_ri.total_lanes();

        let eq_rho_kl_lo = EqTreeLayout { base_lane: l_after_w, vars: 6, hi_slot7_base: s7_cur };
        s7_cur += eq_rho_kl_lo.hi_slot7_lanes_used(); // +8 -> 921

        let parent_stmt_ext_lane_start = s7_cur;
        let parent_stmt_ext_slots: [SlotId; STEP_STMT_WORDS] =
            core::array::from_fn(|i| SumcheckMap::slot_of(parent_stmt_ext_lane_start + i, 7));
        s7_cur += STEP_STMT_WORDS; // +17 -> 938

        let r4fft_t3_slot7_base = s7_cur;
        s7_cur += sc.deg4_end - 1 - sc.deg4_start; // +39 -> 977 <= 1040!
        assert!(s7_cur <= sc.deg2_end, "Deg-2 slot 7 overflow: {s7_cur} > {}", sc.deg2_end);

        let vm_lane_start = l_after_w + eq_rho_kl_lo.total_lanes();
        assert!(vm_lane_start <= 1960, "EqTree overflow: vm_lane_start={vm_lane_start}");

        Self {
            sc,
            const_slots,
            const_slot7_lane_start,
            assert_ranges,
            z_pow_lane_start,
            nz_bit_lane,
            nz_bit_slot,
            re_eta_loc,
            re_rho_kl_locs,
            re_c_pad_sum_loc,
            re_w_out_refill_loc,
            re_w_a_sum_loc,
            parent_stmt_ext_lane_start,
            parent_stmt_ext_slots,
            r4fft_t3_slot7_base,
            dyn_fiber_lane_start,
            lane_evals_lane_start,
            batch_finals,
            batch_seg_val,
            keccak_top,
            keccak_below,
            kg_top_mu,
            kg_top_value,
            kg_top_f,
            kg_last_mu,
            kg_f_in,
            ss_read,
            ss_t_val,
            ss_e_val,
            ss_prod_final_eval,
            ss_prod_r_i,
            ss_prod_finals,
            ss_oh_finals,
            ss_value,
            uni_word_finals,
            uni_be_finals,
            bs_read,
            bs_t_val,
            bs_e_val,
            bs_prod_final_eval,
            bs_prod_r_i,
            bs_prod_finals,
            bs_oh_finals,
            rf_w_eval,
            rf_c_val,
            rf_p_val,
            rf_t_tab,
            rf_s_res,
            rf_layer_finals,
            r4fft_cw_val,
            r4fft_layer_finals,
            par_re_eta,
            par_re_rho_kl,
            par_re_c_pad_sum,
            par_re_w_out_refill,
            par_re_w_a_sum,
            uni_table_val,
            pcs_sigma_mirror,
            pcs_final_mle_mirror,
            pcs_w_eval_mirror,
            pcs_rf_f_alpha_mirror,
            pcs_rf_t_tab_mirror,
            pcs_fold_c0,
            pcs_fold_terms,
            pcs_fold_beta,
            chal_slot_start,
            batch_tau_j,
            batch_tau_i,
            batch_tau_l,
            batch_gamma,
            keccak_r0,
            ss_tau_j,
            ss_tau_i,
            ss_tau_m,
            ss_tau_i2,
            ss_beta,
            ss_gamma,
            uni_tau_outer,
            uni_alpha_outer,
            bs_tau_i,
            bs_tau_m,
            bs_tau_i2,
            bs_beta,
            bs_gamma_ind,
            rf_layer_gammas,
            rf_beta_f,
            rf_beta_rf,
            r4fft_r0,
            r4fft_betas,
            re_beta_re,
            uni_alpha_in,
            uni_gamma_w,
            uni_gamma_be,
            uni_tail_bit,
            uni_tail_slot,
            uni_tail_lane,
            uni_tau_b,
            uni_tau_r,
            uni_tau_l,
            uni_tau_p,
            uni_beta_t,
            uni_beta_f,
            uni_tr_zeta,
            uni_tr_eta,
            uni_tr_refill_scale,
            uni_sqz_zeta,
            pcs_eta,
            pcs_alpha,
            next_free_lane,
            eq_be_ri,
            eq_kg_slot,
            eq_word_ri,
            eq_rho_kl_lo,
            vm_lane_start,
        }
    }
}

/// One squeezed `BinExt` challenge mapped from 5 `(refill_idx, word_off)` squeeze words to a destination slot.
#[derive(Clone, Copy, Debug)]
pub struct SqueezedExtLink {
    pub dst_seg: SegId,
    pub dst_lane: usize,
    pub dst_slot: usize,
    pub val: BinExt,
    pub locs: [(usize, usize); 5],
}

/// All outputs captured by [`record_parent_transcript`].
#[derive(Clone, Debug)]
pub struct ParentTranscriptTrace {
    pub recorded: RecordedTranscript,
    pub ext_links: Vec<SqueezedExtLink>,
    pub squeeze_dst_spans: Vec<SqueezeDstSpan>,
    pub pow_sqz: (u64, usize, usize),
    pub raw_queries: Vec<(u64, usize, usize)>,
    pub batch_r_outer: Vec<BinExt>,
    pub batch_rho_step: Vec<BinExt>,
    /// The Keccak GKR's top point, each layer's `s`, pack and position challenges and `beta`
    /// (from the top), and the input reduction's point.
    pub keccak_r0: Vec<BinExt>,
    pub keccak_s: Vec<BinExt>,
    pub keccak_rho_y: Vec<Vec<BinExt>>,
    pub keccak_rho_x: Vec<Vec<BinExt>>,
    pub keccak_beta: Vec<BinExt>,
    pub keccak_rho_in: Vec<BinExt>,
    pub ss_r_k: Vec<BinExt>,
    pub ss_r_i: Vec<BinExt>,
    pub ss_zp: Vec<BinExt>,
    pub ss_rho_q: Vec<BinExt>,
    pub uni_r_outer: Vec<BinExt>,
    pub bs_r_k: Vec<BinExt>,
    pub bs_r_i: Vec<BinExt>,
    pub bs_zp: Vec<BinExt>,
    pub rf_r0: Vec<BinExt>,
    pub rf_layer_r: Vec<Vec<BinExt>>,
    pub r4fft_r0: Vec<BinExt>,
    pub r4fft_layer_rho_j: Vec<Vec<BinExt>>,
    pub r4fft_betas: Vec<[BinExt; 2]>,
    pub uni_rho: Vec<BinExt>,
    pub uni_tr_zeta: BinExt,
    pub uni_tr_eta: BinExt,
    pub pcs_alpha: BinExt,
    /// `r' = (alpha_0 .. alpha_(F-1), r_tail)`: the fold rounds' `alpha`, then the tail challenges.
    pub pcs_r_prime: Vec<BinExt>,
    /// The fold rounds' `beta`.
    pub pcs_betas: Vec<BinExt>,
}

/// Build a canonical self-consistent all-zero dummy [`ParentProofInput`] used both by
/// `StepVk::build()` (to capture exact static transcript structure) and by `height == 0` genesis steps!
pub fn build_genesis_dummy_parent(step_vk_digest: Digest) -> ParentProofInput {
    let zero_leaf0 = dsig_binfield::merkle::hash_leaf_gf64(0, 0, &[GF2_64::ZERO; 64]);
    let mut h0 = zero_leaf0;
    for lvl in 1..=STEP_MERKLE0_LEVELS {
        h0 = bin_hash_node(0, lvl as u32, 0, &h0, &h0);
    }
    let canopy0 = vec![h0; CANOPY_LEAVES];
    let mut root0 = h0;
    for lvl in (STEP_MERKLE0_LEVELS + 1)..=(STEP_MERKLE0_LEVELS + CANOPY_DEPTH) {
        root0 = bin_hash_node(0, lvl as u32, 0, &root0, &root0);
    }

    let zero_leaf1 = dsig_binfield::merkle::hash_leaf_ext(1, 0, &[BinExt::ZERO; 16]);
    let mut h1 = zero_leaf1;
    for lvl in 1..=STEP_MERKLE1_LEVELS {
        h1 = bin_hash_node(1, lvl as u32, 0, &h1, &h1);
    }
    let canopy1 = vec![h1; CANOPY_LEAVES];
    let mut root1 = h1;
    for lvl in (STEP_MERKLE1_LEVELS + 1)..=(STEP_MERKLE1_LEVELS + CANOPY_DEPTH) {
        root1 = bin_hash_node(1, lvl as u32, 0, &root1, &root1);
    }

    let mut gkr_bytes = vec![0u8; GkrProof::encoded_len(Variant::TurboShake12, STEP_KECCAK_INSTANCES)];
    gkr_bytes[0] = Variant::TurboShake12.tag();
    gkr_bytes[8] = STEP_KECCAK_LOG_INSTANCES as u8;
    let keccak = GkrProof::from_bytes(&gkr_bytes).expect("zero TurboShake12 GkrProof");

    let batch = SimdWordAndProof {
        outer: vec![vec![BinExt::ZERO; 3]; 17],
        finals: [BinExt::ZERO; 3],
        inner: vec![[BinExt::ZERO; 2]; 12],
        seg_val: BinExt::ZERO,
    };

    let canopy = SelfShoutProof {
        read: BinExt::ZERO,
        k_rounds: vec![vec![BinExt::ZERO; 2]; STEP_CANOPY_LOG_K],
        t_val: BinExt::ZERO,
        e_val: BinExt::ZERO,
        prod_rounds: vec![vec![BinExt::ZERO; STEP_CANOPY_D + 1]; STEP_CANOPY_LOG_N],
        prod_finals: vec![BinExt::ZERO; STEP_CANOPY_D],
        one_hot: Some((vec![vec![BinExt::ZERO; 3]; STEP_CANOPY_DV + STEP_CANOPY_LOG_N], [BinExt::ZERO; 6])),
        lin_rounds: vec![vec![BinExt::ZERO; 2]; 7 + STEP_CANOPY_LOG_N],
        value: BinExt::ZERO,
    };

    let unified = UnifiedStepProof {
        outer: vec![vec![BinExt::ZERO; 3]; STEP_OUTER_VARS],
        word_finals: vec![[BinExt::ZERO; 3]; STEP_NUM_WORD_REGIONS],
        be_finals: vec![[BinExt::ZERO; 3]; STEP_NUM_BINEXT_REGIONS],
        bshout: Some(BinExtShoutProof {
            read: BinExt::ZERO,
            k_rounds: vec![[BinExt::ZERO; 2]; STEP_BSHOUT_LOG_K],
            t_val: BinExt::ZERO,
            e_val: BinExt::ZERO,
            prod_rounds: vec![vec![BinExt::ZERO; STEP_BSHOUT_D + 1]; STEP_BSHOUT_LOG_N],
            prod_finals: vec![BinExt::ZERO; STEP_BSHOUT_D],
            oh_rounds: vec![vec![BinExt::ZERO; 3]; STEP_BSHOUT_DV + STEP_BSHOUT_LOG_N],
            oh_finals: [BinExt::ZERO; 6],
        }),
        ring_frob: Some(RingFrobGkrProof {
            w_eval: BinExt::ZERO,
            sc0_rounds: vec![[BinExt::ZERO; 2]; RF_I_VARS],
            c_val: BinExt::ZERO,
            p_val: BinExt::ZERO,
            t_tab: [BinExt::ZERO; 5],
            s_res: [BinExt::ZERO; 5],
            layers: (0..5)
                .map(|d| RingFrobLayerProof {
                    rounds: vec![vec![BinExt::ZERO; 3]; RF_I_VARS],
                    finals: vec![BinExt::ZERO; RF_LAYER_WIRES[d + 1]],
                })
                .collect(),
        }),
        fft_gkr: Some(Radix4FftGkrProof {
            cw_val: BinExt::ZERO,
            layers: (0..STEP_R4FFT_LAYERS)
                .map(|l| Radix4FftLayerProof {
                    rounds: vec![[BinExt::ZERO; 4]; STEP_D_FINAL - 2 * l - 2],
                    finals: [BinExt::ZERO; 4],
                })
                .collect(),
        }),
        refill_eval: Some(RefillEvalProof {
            eta: BinExt::ZERO,
            rho_kl: vec![BinExt::ZERO; STEP_KECCAK_LOG_INSTANCES],
            c_pad_sum: BinExt::ZERO,
            w_out_refill: BinExt::ZERO,
            w_a_sum: BinExt::ZERO,
        }),
        inner: vec![[BinExt::ZERO; 2]; STEP_BIT_VARS],
        table_val: BinExt::ZERO,
    };

    let opening = SlabOpening {
        commitment: BinCommitment { root: root0 },
        batch: None,
        pcs: BinPcsProof {
            lane_evals: vec![[BinExt::ZERO; 64]],
            sumcheck: vec![[BinExt::ZERO; 2]; STEP_WORD_VARS],
            fold_terms: vec![[BinExt::ZERO; 2]; STEP_TOTAL_FOLDS],
            inner_roots: vec![root1],
            final_coeffs: vec![BinExt::ZERO; (1 << STEP_FINAL_VARS) + 1],
            openings: vec![
                TreeOpening {
                    base_fibers: vec![GF2_64::ZERO; 64],
                    ext_fibers: Vec::new(),
                    siblings: Vec::new(),
                },
                TreeOpening {
                    base_fibers: Vec::new(),
                    ext_fibers: vec![BinExt::ZERO; 16],
                    siblings: Vec::new(),
                },
            ],
            pow_nonce: 0,
            canopies: Vec::new(),
        },
    };

    ParentProofInput {
        stmt: StepStmt {
            step_vk_digest,
            genesis_state: [0u8; 32],
            current_state: [0u8; 32],
            height: 0,
            total_txs: 0,
        },
        opening,
        batch,
        keccak,
        canopy,
        unified,
        canopies: [canopy0, canopy1],
    }
}

/// Replay the EXACT parent verifier `BinTranscript` byte-for-byte via [`TranscriptRecorder`],
/// recording every `WitnessSpan`, `const_runs`, `refills`, and squeezed challenge word link!
#[allow(clippy::too_many_arguments)]
pub fn record_parent_transcript(
    layout: &Layout,
    segs: &StepSegs,
    pcs_params: &BinPcsParams,
    batch_sys: &WordSystem,
    slots: &ParentSlots,
    spec_digest_wit: &Digest,
    parent: &ParentProofInput,
) -> Result<ParentTranscriptTrace, &'static str> {
    let keccak = &parent.keccak;
    if keccak.variant() != Variant::TurboShake12
        || keccak.num_instances() != STEP_KECCAK_INSTANCES
        || keccak.layers().len() != KECCAK_GKR_LAYERS
        || keccak.layers().iter().any(|lp| lp.packs.len() != 2 * KECCAK_PACK_ROUNDS)
        || keccak.bottom().len() != 2 * KECCAK_IN_ROUNDS
        || parent.opening.batch.is_some()
        || parent.opening.pcs.lane_evals.len() != 1
        || parent.opening.pcs.inner_roots.len() != 1
        || parent.opening.pcs.final_coeffs.len() != (1 << STEP_FINAL_VARS) + 1
        || parent.opening.pcs.sumcheck.len() != STEP_WORD_VARS
        || parent.opening.pcs.fold_terms.len() != STEP_TOTAL_FOLDS
    {
        return Err("bad parent proof shape");
    }

    let mut rec = TranscriptRecorder::new(STEP_PROTOCOL_LABEL);
    let ext_links = core::cell::RefCell::new(Vec::with_capacity(1100));
    let squeeze_dst_spans = core::cell::RefCell::new(Vec::with_capacity(1150));

    let slot_word = |slot_id: SlotId| -> usize { (slot_id as usize) * 8 };
    let loc_word = |lane: usize, slot: usize| -> usize { ((lane << 3) | slot) * 8 };

    let squeeze_to_slot = |rec: &mut TranscriptRecorder, dst_seg: SegId, slot_id: SlotId| -> BinExt {
        let sqz_off = rec.squeezed_words();
        let (val, locs) = rec.challenge_ext();
        let dst_lane = (slot_id as usize) >> 3;
        let dst_slot = (slot_id as usize) & 7;
        ext_links.borrow_mut().push(SqueezedExtLink { dst_seg, dst_lane, dst_slot, val, locs });
        squeeze_dst_spans.borrow_mut().push(SqueezeDstSpan {
            sqz_word_offset: sqz_off,
            sqz_word_stride: 0,
            seg: dst_seg,
            base_word: slot_word(slot_id),
            stride_words: 0,
            count: 1,
            elem_words: 5,
        });
        val
    };
    let squeeze_to_loc = |rec: &mut TranscriptRecorder, dst_seg: SegId, lane: usize, slot: usize| -> BinExt {
        let sqz_off = rec.squeezed_words();
        let (val, locs) = rec.challenge_ext();
        ext_links.borrow_mut().push(SqueezedExtLink { dst_seg, dst_lane: lane, dst_slot: slot, val, locs });
        squeeze_dst_spans.borrow_mut().push(SqueezeDstSpan {
            sqz_word_offset: sqz_off,
            sqz_word_stride: 0,
            seg: dst_seg,
            base_word: loc_word(lane, slot),
            stride_words: 0,
            count: 1,
            elem_words: 5,
        });
        val
    };
    let squeeze_vec = |rec: &mut TranscriptRecorder, dst_seg: SegId, dst_slots: &[SlotId]| -> Vec<BinExt> {
        dst_slots.iter().map(|&s| squeeze_to_slot(rec, dst_seg, s)).collect()
    };

    let sel_const_bytes = |seg: SegId, sub_vars: usize, sub_idx: usize| -> Vec<u8> {
        let s = layout.segment(seg);
        let mut out = Vec::new();
        let in_seg_top = s.vars - sub_vars;
        for b in 0..in_seg_top {
            let v = if ((sub_idx >> b) & 1) == 1 { BinExt::ONE } else { BinExt::ZERO };
            out.extend_from_slice(&v.to_bytes());
        }
        let sel = s.offset >> s.vars;
        for b in 0..(layout.bit_vars() - s.vars) {
            let v = if ((sel >> b) & 1) == 1 { BinExt::ONE } else { BinExt::ZERO };
            out.extend_from_slice(&v.to_bytes());
        }
        out
    };

    // --------------------------------------------------------------------------------------------
    // 0. SlabVerifier::new_with_params
    // --------------------------------------------------------------------------------------------
    rec.absorb_const(b"dsig-spine/layout", &layout.descriptor());
    rec.absorb_const(b"dsig-spine/layout", &[pcs_params.target.transcript_tag()]);
    let pcs_desc_bytes: Vec<u8> = pcs_params.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect();
    rec.absorb_const(b"dsig-spine/pcs-params", &pcs_desc_bytes);
    let parent_stmt_bytes = parent.stmt.to_bytes();
    rec.absorb_witness_raw(b"dsig-spine/statement", segs.words, SW_PARENT_BYTES_LANE * 32, &parent_stmt_bytes);
    rec.absorb_witness_raw(
        b"dsig-spine/root",
        segs.words,
        SW_ROOTS_LANE * 32,
        &parent.opening.commitment.root,
    );

    // --------------------------------------------------------------------------------------------
    // 1. Coprocessor 0 (`runs = 0`): SimdWordAndCo on `batch`
    // --------------------------------------------------------------------------------------------
    rec.absorb_const(b"dsig-spine/coprocessor", &0u64.to_le_bytes());
    let batch_sys_digest = {
        let buf = batch_sys.to_bytes();
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    };
    rec.absorb_const(b"dsig-spine/simd-word-and", &batch_sys_digest);
    rec.absorb_const(b"dsig-spine/simd-word-and", &(BATCH_LANE_VARS as u64).to_le_bytes());
    rec.absorb_const(b"dsig-spine/simd-word-and", &(segs.batch.0 as u64).to_le_bytes());
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.batch_tau_j);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.batch_tau_i);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.batch_tau_l);

    let mut batch_r_outer = Vec::with_capacity(17);
    for (k, msg) in parent.batch.outer.iter().enumerate() {
        rec.absorb_witness_exts(
            b"dsig-spine/simd-word-and/outer",
            segs.alg_main,
            loc_word(slots.sc.batch_outer + k, 1),
            msg,
        );
        batch_r_outer.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.batch_outer + k, 4));
    }
    rec.absorb_witness_exts(
        b"dsig-spine/simd-word-and/finals",
        segs.alg_main,
        slot_word(slots.batch_finals[0]),
        &parent.batch.finals,
    );
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.batch_gamma);

    let mut batch_rho_step = Vec::with_capacity(12);
    for (k, msg) in parent.batch.inner.iter().enumerate() {
        rec.absorb_witness_exts(
            b"dsig-spine/simd-word-and/inner",
            segs.alg_main,
            loc_word(slots.sc.batch_inner + k, 1),
            msg,
        );
        batch_rho_step.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.batch_inner + k, 3));
    }
    rec.absorb_witness_exts(
        b"dsig-spine/simd-word-and/val",
        segs.alg_main,
        slot_word(slots.batch_seg_val),
        &[parent.batch.seg_val],
    );

    // --------------------------------------------------------------------------------------------
    // 2. Coprocessor 1 (`runs = 1`): KeccakCo(TurboShake12, keccak, 8192)
    // --------------------------------------------------------------------------------------------
    rec.absorb_const(b"dsig-spine/coprocessor", &1u64.to_le_bytes());
    rec.absorb_const(b"keccak-bin-gkr/params", &[1u8, STEP_KECCAK_LOG_INSTANCES as u8]);
    rec.absorb_const(b"keccak-bin-gkr/statement-boundary", b"dsig-spine/keccak");
    let keccak_r0 = squeeze_vec(&mut rec, segs.alg_main, &slots.keccak_r0);
    rec.absorb_witness_exts(b"keccak-gkr/top", segs.alg_main, slot_word(slots.keccak_top), keccak.top());

    // A `KeccakGkrLayout` slot as an 8-slot location of the segment.
    let kg_loc = |lane: usize, slot: usize| ((lane << (KeccakGkrLayout::SLOT_VARS - 3)) | (slot >> 3), slot & 7);
    let mut keccak_s = Vec::with_capacity(KECCAK_GKR_LAYERS);
    let mut keccak_rho_y = Vec::with_capacity(KECCAK_GKR_LAYERS);
    let mut keccak_rho_x = Vec::with_capacity(KECCAK_GKR_LAYERS);
    let mut keccak_beta = Vec::with_capacity(KECCAK_GKR_LAYERS);
    for (l, lp) in keccak.layers().iter().enumerate() {
        let kb = KeccakGkrLayout::kb_lane(l);
        rec.absorb_witness_exts(
            b"keccak-gkr/product",
            segs.keccak_gkr,
            KeccakGkrLayout::slot_word_off(kb, KeccakGkrLayout::B_U),
            &lp.product,
        );
        let (sl, ss) = kg_loc(kb, KeccakGkrLayout::B_S);
        let s = squeeze_to_loc(&mut rec, segs.keccak_gkr, sl, ss);
        // The verifier redraws an `s` in a proper subfield (probability below `2^-159`); the circuit
        // takes the first draw and checks that it generates.
        if !dsig_keccak_gkr::generates(s) {
            return Err("parent Keccak GKR: s lies in a proper subfield");
        }
        let mut rho_y = Vec::with_capacity(KECCAK_PACK_ROUNDS);
        for (k, chunk) in lp.packs.chunks_exact(2).enumerate() {
            let lane = slots.sc.keccak_pack[l] + k;
            rec.absorb_witness_exts(b"keccak-gkr/pack", segs.alg_main, loc_word(lane, 1), chunk);
            rho_y.push(squeeze_to_loc(&mut rec, segs.alg_main, lane, 4));
        }
        let mut rho_x = Vec::with_capacity(11);
        for (k, chunk) in lp.positions.chunks_exact(3).enumerate() {
            let lane = slots.sc.keccak_pos[l] + k;
            rec.absorb_witness_exts(b"keccak-gkr/position", segs.alg_main, loc_word(lane, 1), chunk);
            rho_x.push(squeeze_to_loc(&mut rec, segs.alg_main, lane, 4));
        }
        rec.absorb_witness_exts(
            b"keccak-gkr/values",
            segs.keccak_gkr,
            KeccakGkrLayout::slot_word_off(kb, KeccakGkrLayout::B_T),
            &lp.values,
        );
        let (bl, bs) = kg_loc(l, KeccakGkrLayout::A_BETA);
        keccak_beta.push(squeeze_to_loc(&mut rec, segs.keccak_gkr, bl, bs));
        keccak_s.push(s);
        keccak_rho_y.push(rho_y);
        keccak_rho_x.push(rho_x);
    }
    let mut keccak_rho_in = Vec::with_capacity(KECCAK_IN_ROUNDS);
    for (k, chunk) in keccak.bottom().chunks_exact(2).enumerate() {
        let lane = slots.sc.keccak_in + k;
        rec.absorb_witness_exts(b"keccak-gkr/input", segs.alg_main, loc_word(lane, 1), chunk);
        keccak_rho_in.push(squeeze_to_loc(&mut rec, segs.alg_main, lane, 3));
    }
    rec.absorb_witness_exts(b"keccak-gkr/below", segs.alg_main, slot_word(slots.keccak_below), keccak.below());

    // --------------------------------------------------------------------------------------------
    // 3. Coprocessor 2 (`runs = 2`): SelfShoutCo(canopy, canopy_q, 16, 12, 6, Base4)
    // --------------------------------------------------------------------------------------------
    rec.absorb_const(b"dsig-spine/coprocessor", &2u64.to_le_bytes());
    rec.absorb_const(
        b"dsig-spine/self-shout",
        &[4u8, STEP_CANOPY_LOG_K as u8, STEP_CANOPY_LOG_N as u8, STEP_CANOPY_VAL_BITS as u8],
    );
    rec.absorb_const(b"dsig-spine/self-shout", &(segs.canopy.0 as u64).to_le_bytes());
    rec.absorb_const(b"dsig-spine/self-shout", &(segs.canopy_q.0 as u64).to_le_bytes());
    let ss_tau_j_v = squeeze_vec(&mut rec, segs.alg_main, &slots.ss_tau_j);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.ss_tau_i);
    rec.absorb_witness_exts(b"dsig-spine/self-shout/read", segs.alg_main, slot_word(slots.ss_read), &[parent.canopy.read]);

    let mut ss_r_k = Vec::with_capacity(STEP_CANOPY_LOG_K);
    for (k, msg) in parent.canopy.k_rounds.iter().enumerate() {
        rec.absorb_witness_exts(
            b"dsig-spine/self-shout/k",
            segs.alg_main,
            loc_word(slots.sc.ss_k + k, 1),
            msg,
        );
        ss_r_k.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.ss_k + k, 3));
    }
    rec.absorb_witness_exts(
        b"dsig-spine/self-shout/k-finals",
        segs.alg_main,
        slot_word(slots.ss_t_val),
        &[parent.canopy.t_val, parent.canopy.e_val],
    );

    let mut ss_r_i = Vec::with_capacity(STEP_CANOPY_LOG_N);
    for (k, msg) in parent.canopy.prod_rounds.iter().enumerate() {
        rec.absorb_framed_parts(
            b"dsig-spine/self-shout/prod",
            &[
                FramedPart::WitExts {
                    seg: segs.alg_aux,
                    base_word: loc_word(AUX_CANOPY_PROD_BASE + k, 2),
                    values: &msg[..6],
                },
                FramedPart::WitExts {
                    seg: segs.alg_aux,
                    base_word: loc_word(AUX_CANOPY_PROD_BASE + SumcheckHighDegLayout::STRIDE + k, 0),
                    values: &msg[6..],
                },
            ],
        );
        ss_r_i.push(squeeze_to_loc(&mut rec, segs.alg_aux, AUX_CANOPY_PROD_BASE + k, 1));
    }
    rec.absorb_witness_exts(
        b"dsig-spine/self-shout/prod-finals",
        segs.alg_main,
        slot_word(slots.ss_prod_finals[0]),
        &parent.canopy.prod_finals,
    );

    let (ss_oh_rounds, ss_oh_finals) = parent.canopy.one_hot.as_ref().ok_or("missing Base4 one_hot")?;
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.ss_tau_m);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.ss_tau_i2);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.ss_beta);
    let mut ss_zp = Vec::with_capacity(STEP_CANOPY_DV + STEP_CANOPY_LOG_N);
    for (k, msg) in ss_oh_rounds.iter().enumerate() {
        rec.absorb_witness_exts(
            b"dsig-spine/self-shout/one-hot",
            segs.alg_main,
            loc_word(slots.sc.ss_oh + k, 1),
            msg,
        );
        ss_zp.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.ss_oh + k, 4));
    }
    rec.absorb_witness_exts(
        b"dsig-spine/self-shout/one-hot-finals",
        segs.alg_main,
        slot_word(slots.ss_oh_finals[0]),
        ss_oh_finals,
    );

    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.ss_gamma);
    let mut ss_rho_q = Vec::with_capacity(7 + STEP_CANOPY_LOG_N);
    for (k, msg) in parent.canopy.lin_rounds.iter().enumerate() {
        rec.absorb_witness_exts(
            b"dsig-spine/self-shout/linear",
            segs.alg_main,
            loc_word(slots.sc.ss_lin + k, 1),
            msg,
        );
        ss_rho_q.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.ss_lin + k, 3));
    }
    rec.absorb_witness_exts(
        b"dsig-spine/self-shout/value",
        segs.alg_main,
        slot_word(slots.ss_value),
        &[parent.canopy.value],
    );

    // --------------------------------------------------------------------------------------------
    // 4. Coprocessor 3 (`runs = 3`): UnifiedStepCo (folding 5 prior claims + Radix4FftGkr!)
    // --------------------------------------------------------------------------------------------
    rec.absorb_const(b"dsig-spine/coprocessor", &3u64.to_le_bytes());
    rec.absorb_witness_raw(LABEL_UNI_BIND, segs.words, SW_DIGESTS_LANE * 32, spec_digest_wit);
    rec.absorb_witness_raw(
        LABEL_UNI_VK,
        segs.words,
        SW_PARENT_WORDS_LANE * 32,
        &parent.stmt.step_vk_digest,
    );
    let mut parent_stmt_word_bytes = Vec::with_capacity(STEP_STMT_WORDS * 8);
    for w in parent.stmt.to_words() {
        parent_stmt_word_bytes.extend_from_slice(&w.to_le_bytes());
    }
    rec.absorb_witness_raw(LABEL_UNI_STMT, segs.words, SW_PARENT_WORDS_LANE * 32, &parent_stmt_word_bytes);

    // Absorb 5 prior claims `(z, v)` directly from their existing challenge/value witness slots + constant selector bits!
    rec.absorb_const(LABEL_UNI_PRIOR, &(STEP_NUM_PRIOR_CLAIMS as u64).to_le_bytes());
    let zero_ext_b = BinExt::ZERO.to_bytes();
    let one_ext_b = BinExt::ONE.to_bytes();

    // Prior claim 0: `batch` (`word_vars = 6, row_vars = 5, lane_vars = 6 -> 18` bit vars)
    {
        let sel_b = sel_const_bytes(segs.batch, 18, 0);
        let mut parts: Vec<FramedPart<'_>> = Vec::with_capacity(19);
        for k in 0..12 {
            parts.push(FramedPart::WitExts {
                seg: segs.alg_main,
                base_word: loc_word(slots.sc.batch_inner + k, 3),
                values: &batch_rho_step[k..k + 1],
            });
        }
        for k in 0..6 {
            parts.push(FramedPart::WitExts {
                seg: segs.alg_main,
                base_word: loc_word(slots.sc.batch_outer + 11 + k, 4),
                values: &batch_r_outer[11 + k..12 + k],
            });
        }
        parts.push(FramedPart::Const(&sel_b));
        rec.absorb_framed_parts(LABEL_UNI_PRIOR, &parts);
        rec.absorb_witness_exts(LABEL_UNI_PRIOR, segs.alg_main, slot_word(slots.batch_seg_val), &[parent.batch.seg_val]);
    }
    // Prior claim 1: `keccak` Output
    {
        let sel_b = sel_const_bytes(segs.keccak, 12 + STEP_KECCAK_LOG_INSTANCES, 0);
        rec.absorb_framed_parts(
            LABEL_UNI_PRIOR,
            &[
                FramedPart::WitExts {
                    seg: segs.alg_main,
                    base_word: slot_word(slots.keccak_r0[0]),
                    values: &keccak_r0,
                },
                FramedPart::Const(&one_ext_b),
                FramedPart::Const(&sel_b),
            ],
        );
        rec.absorb_witness_exts(LABEL_UNI_PRIOR, segs.alg_main, slot_word(slots.keccak_top), keccak.top());
    }
    // Prior claim 2: `keccak` Input
    {
        let sel_b = sel_const_bytes(segs.keccak, 12 + STEP_KECCAK_LOG_INSTANCES, 0);
        let mut parts: Vec<FramedPart<'_>> = Vec::with_capacity(13 + STEP_KECCAK_LOG_INSTANCES);
        // The input point: the reduction's positions and places, then the last layer's packs.
        for k in 0..KECCAK_IN_ROUNDS {
            parts.push(FramedPart::WitExts {
                seg: segs.alg_main,
                base_word: loc_word(slots.sc.keccak_in + k, 3),
                values: &keccak_rho_in[k..k + 1],
            });
        }
        for k in 0..KECCAK_PACK_ROUNDS {
            parts.push(FramedPart::WitExts {
                seg: segs.alg_main,
                base_word: loc_word(slots.sc.keccak_pack[KECCAK_GKR_LAYERS - 1] + k, 4),
                values: &keccak_rho_y[KECCAK_GKR_LAYERS - 1][k..k + 1],
            });
        }
        parts.push(FramedPart::Const(&zero_ext_b));
        parts.push(FramedPart::Const(&sel_b));
        rec.absorb_framed_parts(LABEL_UNI_PRIOR, &parts);
        rec.absorb_witness_exts(LABEL_UNI_PRIOR, segs.alg_main, slot_word(slots.keccak_below), keccak.below());
    }
    // Prior claim 3: `canopy` arena
    {
        let sel_b = sel_const_bytes(segs.canopy, STEP_CANOPY_VAL_BITS + STEP_CANOPY_LOG_K, 0);
        let mut parts: Vec<FramedPart<'_>> = Vec::with_capacity(18);
        parts.push(FramedPart::WitExts {
            seg: segs.alg_main,
            base_word: slot_word(slots.ss_tau_j[0]),
            values: &ss_tau_j_v,
        });
        for k in 0..STEP_CANOPY_LOG_K {
            parts.push(FramedPart::WitExts {
                seg: segs.alg_main,
                base_word: loc_word(slots.sc.ss_k + k, 3),
                values: &ss_r_k[k..k + 1],
            });
        }
        parts.push(FramedPart::Const(&sel_b));
        rec.absorb_framed_parts(LABEL_UNI_PRIOR, &parts);
        rec.absorb_witness_exts(LABEL_UNI_PRIOR, segs.alg_main, slot_word(slots.ss_t_val), &[parent.canopy.t_val]);
    }
    // Prior claim 4: `canopy_q`
    {
        let sel_b = sel_const_bytes(segs.canopy_q, 19, 0);
        let mut parts: Vec<FramedPart<'_>> = Vec::with_capacity(20);
        for k in 0..(7 + STEP_CANOPY_LOG_N) {
            parts.push(FramedPart::WitExts {
                seg: segs.alg_main,
                base_word: loc_word(slots.sc.ss_lin + k, 3),
                values: &ss_rho_q[k..k + 1],
            });
        }
        parts.push(FramedPart::Const(&sel_b));
        rec.absorb_framed_parts(LABEL_UNI_PRIOR, &parts);
        rec.absorb_witness_exts(LABEL_UNI_PRIOR, segs.alg_main, slot_word(slots.ss_value), &[parent.canopy.value]);
    }

    // 4a. Merged ragged outer sumcheck.
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tau_outer);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_alpha_outer);
    let mut uni_r_outer = Vec::with_capacity(STEP_OUTER_VARS);
    for (k, msg) in parent.unified.outer.iter().enumerate() {
        rec.absorb_witness_exts(LABEL_UNI_OUTER, segs.alg_main, loc_word(slots.sc.uni_outer + k, 1), msg);
        uni_r_outer.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.uni_outer + k, 4));
    }
    for (m, fin) in parent.unified.word_finals.iter().enumerate() {
        rec.absorb_witness_exts(LABEL_UNI_W_FINALS, segs.alg_main, slot_word(slots.uni_word_finals[m][0]), fin);
    }
    for (m, fin) in parent.unified.be_finals.iter().enumerate() {
        rec.absorb_witness_exts(LABEL_UNI_BE_FINALS, segs.alg_main, slot_word(slots.uni_be_finals[m][0]), fin);
    }

    // 4b. BinExtShout.
    let bs_p = parent.unified.bshout.as_ref().ok_or("missing bshout proof")?;
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.bs_tau_i);
    rec.absorb_witness_exts(LABEL_BS_READ, segs.alg_main, slot_word(slots.bs_read), &[bs_p.read]);
    let mut bs_r_k = Vec::with_capacity(STEP_BSHOUT_LOG_K);
    for (k, msg) in bs_p.k_rounds.iter().enumerate() {
        rec.absorb_witness_exts(LABEL_BS_K, segs.alg_main, loc_word(slots.sc.bshout_k + k, 1), msg);
        bs_r_k.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.bshout_k + k, 3));
    }
    rec.absorb_witness_exts(LABEL_BS_K_FIN, segs.alg_main, slot_word(slots.bs_t_val), &[bs_p.t_val, bs_p.e_val]);
    let mut bs_r_i = Vec::with_capacity(STEP_BSHOUT_LOG_N);
    for (k, msg) in bs_p.prod_rounds.iter().enumerate() {
        rec.absorb_framed_parts(
            LABEL_BS_PROD,
            &[
                FramedPart::WitExts {
                    seg: segs.alg_aux,
                    base_word: loc_word(AUX_BSHOUT_PROD_BASE + k, 2),
                    values: &msg[..6],
                },
                FramedPart::WitExts {
                    seg: segs.alg_aux,
                    base_word: loc_word(AUX_BSHOUT_PROD_BASE + SumcheckHighDegLayout::STRIDE + k, 0),
                    values: &msg[6..],
                },
            ],
        );
        bs_r_i.push(squeeze_to_loc(&mut rec, segs.alg_aux, AUX_BSHOUT_PROD_BASE + k, 1));
    }
    rec.absorb_witness_exts(LABEL_BS_PROD_FIN, segs.alg_main, slot_word(slots.bs_prod_finals[0]), &bs_p.prod_finals);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.bs_tau_m);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.bs_tau_i2);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.bs_beta);
    let mut bs_zp = Vec::with_capacity(3 + STEP_BSHOUT_LOG_N);
    for (k, msg) in bs_p.oh_rounds.iter().enumerate() {
        rec.absorb_witness_exts(LABEL_BS_OH, segs.alg_main, loc_word(slots.sc.bshout_oh + k, 1), msg);
        bs_zp.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.bshout_oh + k, 4));
    }
    rec.absorb_witness_exts(LABEL_BS_OH_FIN, segs.alg_main, slot_word(slots.bs_oh_finals[0]), &bs_p.oh_finals);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.bs_gamma_ind);

    // 4c. RingFrobGkr.
    let rf_p = parent.unified.ring_frob.as_ref().ok_or("missing ring_frob proof")?;
    rec.absorb_witness_exts(LABEL_RF_W_EVAL, segs.alg_main, slot_word(slots.rf_w_eval), &[rf_p.w_eval]);
    let mut rf_r0 = Vec::with_capacity(RF_I_VARS);
    for (k, msg) in rf_p.sc0_rounds.iter().enumerate() {
        rec.absorb_witness_exts(LABEL_RF_SC0, segs.alg_main, loc_word(slots.sc.rf_sc0 + k, 1), msg);
        rf_r0.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.rf_sc0 + k, 3));
    }
    let mut sc0_fin_vals = Vec::with_capacity(12);
    sc0_fin_vals.push(rf_p.c_val);
    sc0_fin_vals.push(rf_p.p_val);
    sc0_fin_vals.extend_from_slice(&rf_p.t_tab);
    sc0_fin_vals.extend_from_slice(&rf_p.s_res);
    rec.absorb_witness_exts(LABEL_RF_SC0_FIN, segs.alg_main, slot_word(slots.rf_c_val), &sc0_fin_vals);

    let mut rf_layer_r = Vec::with_capacity(5);
    for (d, lp) in rf_p.layers.iter().enumerate() {
        if d > 0 {
            let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.rf_layer_gammas[d - 1]);
        }
        let mut lr = Vec::with_capacity(RF_I_VARS);
        for (k, msg) in lp.rounds.iter().enumerate() {
            rec.absorb_witness_exts(LABEL_RF_LAYER, segs.alg_main, loc_word(slots.sc.rf_layers[d] + k, 1), msg);
            lr.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.rf_layers[d] + k, 4));
        }
        rec.absorb_witness_exts(
            LABEL_RF_LAYER_FIN,
            segs.alg_main,
            slot_word(slots.rf_layer_finals[d][0]),
            &lp.finals,
        );
        rf_layer_r.push(lr);
    }
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.rf_beta_f);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.rf_beta_rf);

    // 4d. Radix4FftGkr.
    let fg_p = parent.unified.fft_gkr.as_ref().ok_or("missing fft_gkr proof")?;
    let r4fft_r0 = squeeze_vec(&mut rec, segs.alg_main, &slots.r4fft_r0);
    rec.absorb_witness_exts(LABEL_R4FFT_CW_VAL, segs.alg_main, slot_word(slots.r4fft_cw_val), &[fg_p.cw_val]);
    let mut r4fft_layer_rho_j = Vec::with_capacity(STEP_R4FFT_LAYERS);
    let mut r4fft_betas = Vec::with_capacity(STEP_R4FFT_LAYERS);
    for (l, lp) in fg_p.layers.iter().enumerate() {
        let mut rj = Vec::with_capacity(lp.rounds.len());
        for (k, msg) in lp.rounds.iter().enumerate() {
            rec.absorb_witness_exts(
                LABEL_R4FFT_LAYER,
                segs.alg_main,
                loc_word(slots.sc.r4fft_layers[l] + k, 1),
                msg,
            );
            rj.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.r4fft_layers[l] + k, 5));
        }
        rec.absorb_witness_exts(
            LABEL_R4FFT_FIN,
            segs.alg_main,
            slot_word(slots.r4fft_layer_finals[l][0]),
            &lp.finals,
        );
        let b0 = squeeze_to_slot(&mut rec, segs.alg_main, slots.r4fft_betas[l][0]);
        let b1 = squeeze_to_slot(&mut rec, segs.alg_main, slots.r4fft_betas[l][1]);
        r4fft_layer_rho_j.push(rj);
        r4fft_betas.push([b0, b1]);
    }

    // 4e. RefillEval (parent proof's `RefillEvalProof`, stored contiguously in `slots.par_re_*`,
    //     distinct from THIS step's own `slots.re_*_loc` witness slots!).
    let re_p = parent.unified.refill_eval.as_ref().ok_or("missing refill_eval proof")?;
    {
        let mut msg = Vec::with_capacity(4 + STEP_KECCAK_LOG_INSTANCES);
        msg.push(re_p.eta);
        msg.extend_from_slice(&re_p.rho_kl);
        msg.push(re_p.c_pad_sum);
        msg.push(re_p.w_out_refill);
        msg.push(re_p.w_a_sum);
        rec.absorb_witness_exts(LABEL_REFILL_EVAL, segs.alg_main, slot_word(slots.par_re_eta), &msg);
    }
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.re_beta_re);

    // 4f. Inner sumcheck challenges (exact order of `UnifiedStepCo::verify`!).
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_alpha_in);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_gamma_w);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_gamma_be);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tail_bit);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tail_slot);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tail_lane);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tau_b);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tau_r);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tau_l);
    let _ = squeeze_vec(&mut rec, segs.alg_main, &slots.uni_tau_p);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_beta_t);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_beta_f);
    let uni_tr_zeta = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_tr_zeta);
    let uni_tr_eta = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_tr_eta);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_tr_refill_scale);
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.uni_sqz_zeta);

    let mut uni_rho = Vec::with_capacity(STEP_BIT_VARS);
    for (k, msg) in parent.unified.inner.iter().enumerate() {
        rec.absorb_witness_exts(LABEL_UNI_INNER, segs.alg_main, loc_word(slots.sc.uni_inner + k, 1), msg);
        uni_rho.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.uni_inner + k, 3));
    }
    rec.absorb_witness_exts(
        LABEL_UNI_VAL,
        segs.alg_main,
        slot_word(slots.uni_table_val),
        &[parent.unified.table_val],
    );

    // --------------------------------------------------------------------------------------------
    // 5. BinPcs::verify (1 claim `(uni_rho, uni_table_val)`)
    // --------------------------------------------------------------------------------------------
    rec.absorb_const(b"binpcs/params", &pcs_desc_bytes);
    rec.absorb_witness_raw(
        b"binpcs/root0",
        segs.words,
        SW_ROOTS_LANE * 32,
        &parent.opening.commitment.root,
    );
    rec.absorb_const(b"binpcs/num_claims", &1u64.to_le_bytes());
    {
        let mut parts: Vec<FramedPart<'_>> = Vec::with_capacity(STEP_BIT_VARS);
        for k in 0..STEP_BIT_VARS {
            parts.push(FramedPart::WitExts {
                seg: segs.alg_main,
                base_word: loc_word(slots.sc.uni_inner + k, 3),
                values: &uni_rho[k..k + 1],
            });
        }
        rec.absorb_framed_parts(b"binpcs/point", &parts);
    }
    rec.absorb_witness_exts(
        b"binpcs/value",
        segs.alg_main,
        slot_word(slots.uni_table_val),
        &[parent.unified.table_val],
    );

    rec.absorb_witness_exts(
        b"binpcs/lanes",
        segs.alg_main,
        loc_word(slots.lane_evals_lane_start, 0),
        &parent.opening.pcs.lane_evals[0],
    );
    let _ = squeeze_to_slot(&mut rec, segs.alg_main, slots.pcs_eta);
    let pcs_alpha = squeeze_to_slot(&mut rec, segs.alg_main, slots.pcs_alpha);

    // The opening's one sum-check. A fold round (`0..10`) absorbs `(c0, c2)` (`c0` from its own
    // slot, `c2` from the chain) and `(e0, e1)`, and squeezes `alpha` into the chain and `beta`;
    // the stage-1 root follows round 5. Then the final polynomial (its `2^12` low coefficients in
    // `alg_aux`, its high coefficient in the layer-1 gadget) and the tail rounds `10..22`.
    let pcs = &parent.opening.pcs;
    let mut pcs_r_prime = Vec::with_capacity(STEP_WORD_VARS);
    let mut pcs_betas = Vec::with_capacity(STEP_TOTAL_FOLDS);
    for (k, msg) in pcs.sumcheck.iter().enumerate() {
        if k < STEP_TOTAL_FOLDS {
            rec.absorb_framed_parts(
                b"binpcs/sumcheck",
                &[
                    FramedPart::WitExts { seg: segs.alg_main, base_word: slot_word(slots.pcs_fold_c0[k]), values: &msg[..1] },
                    FramedPart::WitExts { seg: segs.alg_main, base_word: loc_word(slots.sc.pcs_ring_sc + k, 2), values: &msg[1..] },
                ],
            );
            rec.absorb_witness_exts(b"binpcs/fold_terms", segs.alg_main, slot_word(slots.pcs_fold_terms[2 * k]), &pcs.fold_terms[k]);
            pcs_r_prime.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.pcs_ring_sc + k, 3));
            pcs_betas.push(squeeze_to_slot(&mut rec, segs.alg_main, slots.pcs_fold_beta[k]));
            if k == 5 {
                rec.absorb_witness_raw(b"binpcs/inner_root", segs.words, SW_ROOTS_LANE * 32 + 7, &pcs.inner_roots[0]);
            }
            continue;
        }
        if k == STEP_TOTAL_FOLDS {
            let (hl, hs) = StepGadgets::layer1_layout().high_loc();
            rec.absorb_framed_parts(
                b"binpcs/final",
                &[
                    FramedPart::WitExts { seg: segs.alg_aux, base_word: loc_word(AUX_FINAL_MLE_COEFFS, 0), values: &pcs.final_coeffs[..1 << STEP_FINAL_VARS] },
                    FramedPart::WitExts { seg: segs.alg_main, base_word: loc_word(hl, hs), values: &pcs.final_coeffs[1 << STEP_FINAL_VARS..] },
                ],
            );
        }
        rec.absorb_witness_exts(b"binpcs/sumcheck", segs.alg_main, loc_word(slots.sc.pcs_ring_sc + k, 1), msg);
        pcs_r_prime.push(squeeze_to_loc(&mut rec, segs.alg_main, slots.sc.pcs_ring_sc + k, 3));
    }

    // Pre-query PoW nonce & check word.
    rec.absorb_witness_raw(
        b"binpcs/pow",
        segs.words,
        SW_CTRL_LANE * 32 + CTRL_POW_NONCE,
        &parent.opening.pcs.pow_nonce.to_le_bytes(),
    );
    let pow_off = rec.squeezed_words();
    let pow_sqz = rec.next_u64();
    squeeze_dst_spans.borrow_mut().push(SqueezeDstSpan {
        sqz_word_offset: pow_off,
        sqz_word_stride: 0,
        seg: segs.words,
        base_word: SW_CTRL_LANE * 32 + CTRL_POW_SQZ,
        stride_words: 0,
        count: 1,
        elem_words: 1,
    });

    // Sample `STEP_Q` raw query words.
    let raw_q_off = rec.squeezed_words();
    let mut raw_queries = Vec::with_capacity(STEP_Q);
    for _ in 0..STEP_Q {
        raw_queries.push(rec.next_u64());
    }
    squeeze_dst_spans.borrow_mut().push(SqueezeDstSpan {
        sqz_word_offset: raw_q_off,
        sqz_word_stride: 1,
        seg: segs.words,
        base_word: SW_Q_LANE_BASE * 32 + SW_W_RAW_Q,
        stride_words: 32,
        count: STEP_Q,
        elem_words: 1,
    });

    Ok(ParentTranscriptTrace {
        recorded: rec.finish(),
        ext_links: ext_links.into_inner(),
        squeeze_dst_spans: squeeze_dst_spans.into_inner(),
        pow_sqz,
        raw_queries,
        batch_r_outer,
        batch_rho_step,
        keccak_r0,
        keccak_s,
        keccak_rho_y,
        keccak_rho_x,
        keccak_beta,
        keccak_rho_in,
        ss_r_k,
        ss_r_i,
        ss_zp,
        ss_rho_q,
        uni_r_outer,
        bs_r_k,
        bs_r_i,
        bs_zp,
        rf_r0,
        rf_layer_r,
        r4fft_r0,
        r4fft_layer_rho_j,
        r4fft_betas,
        uni_rho,
        uni_tr_zeta,
        uni_tr_eta,
        pcs_alpha,
        pcs_r_prime,
        pcs_betas,
    })
}

/// Construct the fixed standalone coprocessors shared between `prove_sheetpan_step` and `verify_sheetpan_step`.
pub fn build_fixed_coprocessors(layout: &Layout, segs: &StepSegs) -> (WordSystem, KeccakCo, SelfShoutCo) {
    let batch_sys = receipt_slot_word_system();
    let keccak_co = KeccakCo {
        variant: Variant::TurboShake12,
        seg: segs.keccak,
        instances: STEP_KECCAK_INSTANCES,
    };
    let canopy_co = SelfShoutCo::new(
        layout,
        "canopy",
        "canopy_q",
        STEP_CANOPY_LOG_K,
        STEP_CANOPY_LOG_N,
        STEP_CANOPY_VAL_BITS,
        ShoutDigitBase::Base4,
    )
    .expect("valid canopy SelfShoutCo");
    (batch_sys, keccak_co, canopy_co)
}

/// Permutations of the receipt chain in `S_KECCAK`: `BATCH_LANES` absorbs and two openings.
pub const RECEIPT_PERMS: usize = BATCH_LANES + 2;

/// Fixed `S_KECCAK` permutation partition (`total_perms <= 8,192`).
#[derive(Clone, Copy, Debug)]
pub struct KeccakPlan {
    pub t_abs: usize,
    pub t_refill: usize,
    /// `Leaf0` blocks `1, 2` (`2 * Q`) + `Leaf1` blocks `1, 2, 3` (`3 * Q`).
    pub k_leaf0_b1: usize,
    pub k_leaf0_b2: usize,
    pub k_leaf1_b1: usize,
    pub k_leaf1_b2: usize,
    pub k_leaf1_b3: usize,
    /// Final leaf blocks (`Leaf0_b3` then `Leaf1_b4`, `2 * Q` contiguous right before `k_merkle`!).
    pub k_leaf0_b3: usize,
    pub k_leaf1_b4: usize,
    /// Contiguous Merkle + Canopy + P_VK + Leaf0_b0 + Leaf1_b0 zero-capacity block!
    pub k_merkle: usize, // `14 * Q`: M0[0..6] & M1[0..5] interleaved (`11 * Q`) + M0[6..9] (`3 * Q`)
    pub k_canopy01: usize, // `512` perms (`[2..256]` internal, `[256..512]` leaf parents; `[2]=C0 root`, `[3]=C1 root`)
    pub k_p_vk: usize, // `1` perm (`hash_node(spec_digest_wit, prog_digest) == self.step_vk_digest`)
    pub k_leaf0_b0: usize, // `Q` perms
    pub k_leaf1_b0: usize, // `Q` perms
    /// Receipt chain Block 0 (`RECEIPT_PERMS`, last of the zero-capacity block): one absorb per
    /// receipt, then the re-hash of `prev_state` and of `genesis_state`.
    pub k_rcpt_b0: usize,
    /// Receipt chain Block 1 (`RECEIPT_PERMS`, chained capacity from `k_rcpt_b0`).
    pub k_rcpt_b1: usize,
    /// Receipt chain Block 2 (`RECEIPT_PERMS`, chained from `k_rcpt_b1` with RFC 9861 `0x2C`/`0x80` pad).
    pub k_rcpt_b2: usize,
    pub k_prog: usize, // `n_prog` perms (`P_PROG` hashing `P_w || const_pool`)
    pub n_prog: usize,
    pub total_used: usize,
}

impl KeccakPlan {
    pub fn build(t_abs: usize, t_refill: usize, n_prog: usize) -> Self {
        let q = STEP_Q;
        let m_tot = STEP_MERKLE0_LEVELS + STEP_MERKLE1_LEVELS; // 11 + 7 = 18
        let mut cur = t_abs + t_refill;
        let k_leaf0_b1 = cur; cur += q;
        let k_leaf0_b2 = cur; cur += q;
        let k_leaf1_b1 = cur; cur += q;
        let k_leaf0_b3 = cur; cur += q;
        let k_leaf1_b4 = cur; cur += q;
        let k_merkle = cur; cur += m_tot * q;
        // 256-align `k_canopy01` so both `[+2..+256]` (`Child`) and `[+256..+512]` (`CrossSegMask`) have 0 carry DP!
        let k_canopy01 = cur.next_multiple_of(256);
        cur = k_canopy01 + 512;
        let k_p_vk = cur; cur += 1;
        let k_leaf0_b0 = cur; cur += q;
        let k_leaf1_b0 = cur; cur += q;
        let k_rcpt_b0 = cur; cur += RECEIPT_PERMS;
        let k_leaf1_b2 = cur; cur += q;
        let k_leaf1_b3 = cur; cur += q;
        let k_rcpt_b1 = cur; cur += RECEIPT_PERMS;
        let k_rcpt_b2 = cur; cur += RECEIPT_PERMS;
        let k_prog = cur; cur += n_prog;
        let total_used = cur;
        assert!(
            total_used <= STEP_KECCAK_INSTANCES,
            "S_KECCAK overflow: used {total_used} > {STEP_KECCAK_INSTANCES} (t_abs={t_abs}, t_refill={t_refill}, n_prog={n_prog})"
        );
        Self {
            t_abs,
            t_refill,
            k_leaf0_b1,
            k_leaf0_b2,
            k_leaf1_b1,
            k_leaf1_b2,
            k_leaf1_b3,
            k_leaf0_b3,
            k_leaf1_b4,
            k_merkle,
            k_canopy01,
            k_p_vk,
            k_leaf0_b0,
            k_leaf1_b0,
            k_rcpt_b0,
            k_rcpt_b1,
            k_rcpt_b2,
            k_prog,
            n_prog,
            total_used,
        }
    }

    /// Block-0 permutation that re-hashes the absorbed message behind `prev_state`.
    #[inline]
    pub fn k_rcpt_prev_b0(&self) -> usize {
        self.k_rcpt_b0 + BATCH_LANES
    }

    /// Block-1 permutation that re-hashes the absorbed message behind `prev_state`.
    #[inline]
    pub fn k_rcpt_prev_b1(&self) -> usize {
        self.k_rcpt_b1 + BATCH_LANES
    }

    /// Block-2 permutation whose output root equals `prev_state`.
    #[inline]
    pub fn k_rcpt_prev_b2(&self) -> usize {
        self.k_rcpt_b2 + BATCH_LANES
    }

    /// Block-0 permutation that re-hashes the absorbed message behind `genesis_state`.
    #[inline]
    pub fn k_rcpt_genesis_b0(&self) -> usize {
        self.k_rcpt_b0 + BATCH_LANES + 1
    }

    /// Block-1 permutation that re-hashes the absorbed message behind `genesis_state`.
    #[inline]
    pub fn k_rcpt_genesis_b1(&self) -> usize {
        self.k_rcpt_b1 + BATCH_LANES + 1
    }

    /// Block-2 permutation whose output root equals `genesis_state`.
    #[inline]
    pub fn k_rcpt_genesis_b2(&self) -> usize {
        self.k_rcpt_b2 + BATCH_LANES + 1
    }

    #[inline]
    pub fn m0_perm(&self, lvl: usize, q: usize) -> usize {
        assert!(lvl < STEP_MERKLE0_LEVELS && q < STEP_Q);
        if lvl < STEP_MERKLE1_LEVELS {
            self.k_merkle + (2 * lvl) * STEP_Q + q
        } else {
            self.k_merkle + (2 * STEP_MERKLE1_LEVELS + (lvl - STEP_MERKLE1_LEVELS)) * STEP_Q + q
        }
    }

    #[inline]
    pub fn m1_perm(&self, lvl: usize, q: usize) -> usize {
        assert!(lvl < STEP_MERKLE1_LEVELS && q < STEP_Q);
        self.k_merkle + (2 * lvl + 1) * STEP_Q + q
    }

    #[inline]
    pub fn m0_mask_idx(&self, lvl: usize, q: usize) -> usize {
        self.m0_perm(lvl, q) - self.k_merkle
    }

    #[inline]
    pub fn m1_mask_idx(&self, lvl: usize, q: usize) -> usize {
        self.m1_perm(lvl, q) - self.k_merkle
    }
}

/// Static `Layer0`/`Layer1`/`FinalMle`/`KeccakGkr`/`RingFrobGkr`/`Radix4FftGkr`/`Sigma`/`HighDeg` gadget descriptors.
#[derive(Clone, Debug)]
pub struct StepGadgets {
    pub layer0: Layer0BaseFoldLayout,
    pub layer1: Layer1BaseFoldLayout,
    pub final_mle: FinalMleLayout,
    pub bshout_prod: SumcheckHighDegLayout,
    pub canopy_prod: SumcheckHighDegLayout,
    pub keccak_gkr: KeccakGkrLayout,
    pub ring_frob: RingFrobGkrSpec,
    pub fft_gkr: Radix4FftGkrSpec,
    pub sigma: SigmaLayout,
}

impl StepGadgets {
    /// The layer-1 fold gadget at the bottom of `alg_main` (its fibers at lane `0`, where the
    /// stage-0 to stage-1 lookups address them).
    pub const fn layer1_layout() -> Layer1BaseFoldLayout {
        Layer1BaseFoldLayout { fiber_base: 0, fold_base: 2 * STEP_Q, chal_lane: 4 * STEP_Q, q_count: STEP_Q }
    }

    pub fn build(segs: &StepSegs) -> Self {
        Self {
            layer0: Layer0BaseFoldLayout { q_count: STEP_Q },
            layer1: Self::layer1_layout(),
            final_mle: FinalMleLayout {
                coeffs_base: AUX_FINAL_MLE_COEFFS,
                fold_base: AUX_FINAL_MLE_FOLD,
            },
            bshout_prod: SumcheckHighDegLayout {
                base_lane: AUX_BSHOUT_PROD_BASE,
                count: STEP_BSHOUT_LOG_N,
                deg: STEP_BSHOUT_D + 1,
            },
            canopy_prod: SumcheckHighDegLayout {
                base_lane: AUX_CANOPY_PROD_BASE,
                count: STEP_CANOPY_LOG_N,
                deg: STEP_CANOPY_D + 1,
            },
            keccak_gkr: KeccakGkrLayout { seg: segs.keccak_gkr },
            ring_frob: RingFrobGkrSpec {
                seg: segs.alg_aux,
                lane_vars: 12,
                base_lane: AUX_RING_FROB_BASE,
            },
            fft_gkr: Radix4FftGkrSpec {
                d0: STEP_D0,
                total_folds: STEP_TOTAL_FOLDS,
                final_vars: STEP_FINAL_VARS,
                log_inv_rate: STEP_LOG_INV_RATE,
                cw_seg: segs.canopy,
                coeffs_seg: segs.alg_aux,
                coeffs_sub: 0,
            },
            sigma: SigmaLayout { base_lane: AUX_SIGMA_BASE },
        }
    }
}

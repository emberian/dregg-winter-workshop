//! Flat block-wide linear IVC prover, verifier, wire serialization, and optional
//! `SlabOuterLabProof` (`SPA1`) chain-tip wrapper. The step it recurses over (called `SpineStep`
//! below) absorbs `BATCH_LANES` conservation receipts into a receipt chain
//! ([`crate::receipt_step`]): each is checked by the Lean-emitted slot circuit and hashed into
//! the chain root on the step's Keccak coprocessor, and each step re-hashes the blocks behind
//! `prev_state` and `genesis_state` to carry the last nullifier, balance, asset and anchor era.

use dsig_binfield::merkle::bin_canopy_root;
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinTranscript};
use dsig_compress::{SecurityTier, SlabOuterLabParams, SlabOuterLabProof, SlabOuterLabProver, SlabOuterLabVerifier};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::GkrProof;
use dsig_slab::PointerLinkProof;
use dsig_slab::word_ops::{SimdWordAndCo, SimdWordAndProof};
use dsig_slab::{SlabOpening, SlabProver, SlabVerifier};

use crate::circuit::{StepError, StepVk, synthesize_absorbed};
use crate::circuit_layout::{
    CANOPY_DEPTH, CANOPY_LEAVES, ParentProofInput, STEP_PROTOCOL_LABEL,
};
use crate::receipt_step::{BushelReceipt, ReceiptChainTip, ReceiptStepError, execute_receipt_batch};
use crate::stmt::{BATCH_LANES, STEP_STMT_WIRE_BYTES, StepStmt};
use crate::unified::{UnifiedStepCo, UnifiedStepProof};

/// Canonical 4-byte wire tag for [`SheetpanStepProof::to_bytes`].
pub const SHEETPAN_STEP_MAGIC: [u8; 4] = *b"SSP1";
/// Canonical 4-byte wire tag for [`SheetpanOuterLabTipProof::to_bytes`].
pub const SHEETPAN_STEP_OUTERLAB_MAGIC: [u8; 4] = *b"SSA1";

/// Pure-Keccak (`BinPcs` + `TurboShake12`) recursive IVC proof for one flat block-wide `SpineStep`.
///
/// Carries the `SlabOpening`, the 4 coprocessor proofs (`SimdWordAndCo`, `KeccakCo`, the canopy lookup `PointerLinkCo`,
/// `UnifiedStepCo`), and Top-`8` Merkle canopy leaves (`canopies`) for child recursive steps.
/// [`verify_sheetpan_step`] checks both canopy vectors against the Stage 0 and Stage 1 Merkle roots
/// so malformed canopies cannot poison height `h + 1` or malleate block digests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanStepProof {
    pub stmt: StepStmt,
    pub opening: SlabOpening,
    pub batch: SimdWordAndProof,
    pub keccak: GkrProof,
    pub canopy: PointerLinkProof,
    pub unified: UnifiedStepProof,
    /// Stage 0 and Stage 1 Top-`8` Merkle canopy leaves (`256` digests each) used when proving the
    /// next recursive step.
    pub canopies: [Vec<BinDigest>; 2],
}

impl SheetpanStepProof {
    /// Convert this proof into a [`ParentProofInput`] for proving the next recursive height.
    pub fn to_parent_input(&self) -> ParentProofInput {
        ParentProofInput {
            stmt: self.stmt.clone(),
            opening: self.opening.clone(),
            batch: self.batch.clone(),
            keccak: self.keccak.clone(),
            canopy: self.canopy.clone(),
            unified: self.unified.clone(),
            canopies: self.canopies.clone(),
        }
    }

    /// Wire byte length of the standalone verifiable proof (excluding the prover-side Merkle canopy
    /// hint slices used only by child recursive provers).
    pub fn verifier_proof_bytes(&self) -> usize {
        COUNT_BYTES
            + STEP_STMT_WIRE_BYTES
            + 5 * COUNT_BYTES
            + self.opening.to_bytes().len()
            + self.batch.to_bytes().len()
            + self.keccak.to_bytes().len()
            + self.canopy.to_bytes().len()
            + self.unified.to_bytes().len()
    }

    /// Canonical 8-byte-aligned binary encoding including the Merkle canopy leaves.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(&SHEETPAN_STEP_MAGIC);
        w.part(&self.stmt.to_wire_bytes());
        for part in [
            self.opening.to_bytes(),
            self.batch.to_bytes(),
            self.keccak.to_bytes(),
            self.canopy.to_bytes(),
            self.unified.to_bytes(),
        ] {
            w.count(part.len());
            w.part(&part);
        }
        for c in &self.canopies {
            w.count(c.len());
            w.digests(c);
        }
        w.finish()
    }

    /// Decode a canonical [`SheetpanStepProof`] produced by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(&SHEETPAN_STEP_MAGIC)?;
        let stmt = StepStmt::from_wire_bytes(r.part(STEP_STMT_WIRE_BYTES)?)?;
        let opening = SlabOpening::from_bytes(take_part(&mut r)?)?;
        let batch = SimdWordAndProof::from_bytes(take_part(&mut r)?)?;
        let keccak = GkrProof::from_bytes(take_part(&mut r)?)?;
        let canopy = PointerLinkProof::from_bytes(take_part(&mut r)?)?;
        let unified = UnifiedStepProof::from_bytes(take_part(&mut r)?)?;
        let mut take_canopy = || {
            let n = r.count_within(CANOPY_LEAVES, BIN_DIGEST_BYTES)?;
            if n != CANOPY_LEAVES {
                return None;
            }
            r.digests(n)
        };
        let canopies = [take_canopy()?, take_canopy()?];
        r.finish()?;
        Some(Self { stmt, opening, batch, keccak, canopy, unified, canopies })
    }
}

/// A part after its byte length.
fn take_part<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let len = r.count()?;
    r.part(len)
}

/// Compressed `Ring71` `SlabOuterLabProof` (`SPA1`) chain-tip proof wrapping one flat `SpineStep`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanOuterLabTipProof {
    pub stmt: StepStmt,
    pub outerlab: SlabOuterLabProof,
    pub batch: SimdWordAndProof,
    pub keccak: GkrProof,
    pub canopy: PointerLinkProof,
    pub unified: UnifiedStepProof,
}

/// Canonical [`SlabOuterLabParams`] for `SSA1` chain-tip proofs: enforces [`SecurityTier::Standard128`]
/// (`128.2`-bit quantum Core-SVP) rather than silently downgrading to `Everyday80`.
pub fn sheetpan_outerlab_params(vk: &StepVk) -> Option<SlabOuterLabParams> {
    SlabOuterLabParams::for_layout_with_tier(&vk.layout, SecurityTier::Standard128)
}

impl SheetpanOuterLabTipProof {
    /// Canonical binary encoding: `b"SSA1" || stmt(136B) || outerlab || batch || keccak || canopy || unified`.
    pub fn to_bytes(&self, vk: &StepVk) -> Option<Vec<u8>> {
        let outerlab_params = sheetpan_outerlab_params(vk)?;
        let mut w = Writer::new();
        w.tag(&SHEETPAN_STEP_OUTERLAB_MAGIC);
        w.part(&self.stmt.to_wire_bytes());
        for part in [
            self.outerlab.to_bytes(&outerlab_params),
            self.batch.to_bytes(),
            self.keccak.to_bytes(),
            self.canopy.to_bytes(),
            self.unified.to_bytes(),
        ] {
            w.count(part.len());
            w.part(&part);
        }
        Some(w.finish())
    }

    /// Decode a canonical [`SheetpanOuterLabTipProof`] against `vk`.
    pub fn from_bytes(vk: &StepVk, bytes: &[u8]) -> Option<Self> {
        let outerlab_params = sheetpan_outerlab_params(vk)?;
        let mut r = Reader::new(bytes);
        r.tag(&SHEETPAN_STEP_OUTERLAB_MAGIC)?;
        let stmt = StepStmt::from_wire_bytes(r.part(STEP_STMT_WIRE_BYTES)?)?;
        let outerlab = SlabOuterLabProof::from_bytes(&outerlab_params, take_part(&mut r)?)?;
        let batch = SimdWordAndProof::from_bytes(take_part(&mut r)?)?;
        let keccak = GkrProof::from_bytes(take_part(&mut r)?)?;
        let canopy = PointerLinkProof::from_bytes(take_part(&mut r)?)?;
        let unified = UnifiedStepProof::from_bytes(take_part(&mut r)?)?;
        r.finish()?;
        Some(Self { stmt, outerlab, batch, keccak, canopy, unified })
    }
}

/// The statement of the step that absorbs `receipts` from `prev`, the tip it reaches, and the
/// parent proof in the form the witness filler takes.
fn prepare_step_inputs(
    vk: &StepVk,
    genesis: &ReceiptChainTip,
    prev: &ReceiptChainTip,
    receipts: &[BushelReceipt; BATCH_LANES],
    parent: Option<&SheetpanStepProof>,
) -> Result<(StepStmt, ReceiptChainTip, Vec<u64>), StepError> {
    if !genesis.is_consistent() || !prev.is_consistent() {
        return Err(StepError::Receipt(ReceiptStepError::BadOpening));
    }
    let genesis_state = genesis.state.root_bytes();
    let prev_state = prev.state.root_bytes();
    let absorbed = execute_receipt_batch(&genesis.params(), &prev.state, receipts).map_err(StepError::Receipt)?;
    let tip = absorbed[BATCH_LANES - 1].tip;
    let current_state = tip.state.root_bytes();
    let (height, total_txs, parent_input) = match parent {
        None => {
            if prev_state != genesis_state {
                return Err(StepError::BadStatement("genesis prev_state != genesis_state"));
            }
            (0u64, BATCH_LANES as u64, None)
        }
        Some(p) => {
            if p.stmt.step_vk_digest != vk.step_vk_digest {
                return Err(StepError::BadParent("parent step_vk_digest mismatch"));
            }
            if p.stmt.genesis_state != genesis_state {
                return Err(StepError::BadParent("parent genesis_state mismatch"));
            }
            if p.stmt.current_state != prev_state {
                return Err(StepError::BadParent("parent current_state != prev_state"));
            }
            if p.canopies[0].len() != CANOPY_LEAVES || p.canopies[1].len() != CANOPY_LEAVES {
                return Err(StepError::BadParent("parent canopy length mismatch"));
            }
            let h = p.stmt.height.checked_add(1).ok_or(StepError::BadStatement("height overflow"))?;
            let tx_cnt = p
                .stmt
                .total_txs
                .checked_add(BATCH_LANES as u64)
                .ok_or(StepError::BadStatement("total_txs overflow"))?;
            (h, tx_cnt, Some(p.to_parent_input()))
        }
    };
    let stmt = StepStmt {
        step_vk_digest: vk.step_vk_digest,
        genesis_state,
        current_state,
        height,
        total_txs,
    };
    let words = synthesize_absorbed(vk, &stmt, genesis, prev, &absorbed, parent_input.as_ref())?;
    Ok((stmt, tip, words))
}

/// Low-level prover operating directly on a pre-built `words` table and statement (useful both
/// internally and for adversarial witness-level soundness tests).
pub fn prove_sheetpan_step_from_witness(
    vk: &StepVk,
    stmt: &StepStmt,
    words: Vec<u64>,
    seed: [u8; 32],
) -> Result<SheetpanStepProof, StepError> {
    let mut t = BinTranscript::new(STEP_PROTOCOL_LABEL);
    let mut rng = XofRng::from_seed(seed);
    let stmt_bytes = stmt.to_bytes();

    let mut sp = SlabProver::commit_with_params(
        vk.layout.clone(),
        words,
        vk.pcs_params.clone(),
        &stmt_bytes,
        &mut t,
    )
    .map_err(|e| StepError::Prover(format!("commit_with_params failed: {e:?}")))?;

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, crate::circuit_layout::batch_lane_vars(&vk.batch_sys))
        .map_err(|e| StepError::Prover(format!("batch_co init failed: {e:?}")))?;
    let batch = sp
        .run(&batch_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("batch prove failed: {e:?}")))?;
    let keccak = sp
        .run(&vk.keccak_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("keccak prove failed: {e:?}")))?;
    let canopy = sp
        .run(&vk.canopy_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("canopy prove failed: {e:?}")))?;

    let prior_claims = sp.take_claims();
    let dyn_vals = stmt.to_words();
    let uni_co = UnifiedStepCo {
        spec: &vk.spec,
        vk_digest: vk.step_vk_digest,
        dynamic_values: &dyn_vals,
        prior_claims: &prior_claims,
        bound: false,
    };
    let unified = sp
        .run(&uni_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("unified prove failed: {e:?}")))?;

    let (opening, canopies_vec) = sp
        .open_with_canopy(CANOPY_DEPTH, &mut t)
        .map_err(|e| StepError::Prover(format!("open_with_canopy failed: {e:?}")))?;
    if canopies_vec.len() != 2 {
        return Err(StepError::Prover(format!(
            "expected 2 canopy stages, got {}",
            canopies_vec.len()
        )));
    }
    let canopies = [canopies_vec[0].clone(), canopies_vec[1].clone()];

    Ok(SheetpanStepProof { stmt: stmt.clone(), opening, batch, keccak, canopy, unified, canopies })
}

/// Prove one flat block-wide linear `SpineStep` (either genesis `parent = None`, or recursive step
/// `parent = Some(prev_proof)` verifying `prev_proof` in-circuit under the identical [`StepVk`]).
///
/// `genesis` is the chain's genesis tip ([`crate::receipt_step::ReceiptChainParams::genesis_tip`])
/// and `prev` the tip the step starts from (`genesis` itself at height `0`, else the tip
/// returned with the parent proof). Returns the proof and the tip the step reaches.
pub fn prove_sheetpan_step(
    vk: &StepVk,
    genesis: &ReceiptChainTip,
    prev: &ReceiptChainTip,
    receipts: &[BushelReceipt; BATCH_LANES],
    parent: Option<&SheetpanStepProof>,
    seed: [u8; 32],
) -> Result<(SheetpanStepProof, ReceiptChainTip), StepError> {
    let (stmt, tip, words) = prepare_step_inputs(vk, genesis, prev, receipts, parent)?;
    Ok((prove_sheetpan_step_from_witness(vk, &stmt, words, seed)?, tip))
}

/// Verify a pure-Keccak [`SheetpanStepProof`] against the fixed [`StepVk`].
pub fn verify_sheetpan_step(vk: &StepVk, proof: &SheetpanStepProof) -> Result<(), StepError> {
    if proof.stmt.step_vk_digest != vk.step_vk_digest {
        return Err(StepError::Verifier("step_vk_digest mismatch".into()));
    }
    if proof.canopies[0].len() != CANOPY_LEAVES || proof.canopies[1].len() != CANOPY_LEAVES {
        return Err(StepError::Verifier("canopy length mismatch".into()));
    }
    if vk.pcs_params.fold_schedule.len() != 2 || proof.opening.pcs.inner_roots.is_empty() {
        return Err(StepError::Verifier("unexpected PCS stage count for canopy check".into()));
    }
    let d0 = vk.pcs_params.word_vars + vk.pcs_params.log_inv_rate - vk.pcs_params.fold_schedule[0];
    let d1 = d0 - vk.pcs_params.fold_schedule[1];
    if bin_canopy_root(0, d0, &proof.canopies[0]) != Some(proof.opening.commitment.root) {
        return Err(StepError::Verifier("stage-0 canopy root mismatch".into()));
    }
    if bin_canopy_root(1, d1, &proof.canopies[1]) != Some(proof.opening.pcs.inner_roots[0]) {
        return Err(StepError::Verifier("stage-1 canopy root mismatch".into()));
    }
    let mut t = BinTranscript::new(STEP_PROTOCOL_LABEL);
    let stmt_bytes = proof.stmt.to_bytes();

    let mut sv = SlabVerifier::new_with_params(
        vk.layout.clone(),
        &proof.opening.commitment,
        vk.pcs_params.clone(),
        &stmt_bytes,
        &mut t,
    )
    .map_err(|e| StepError::Verifier(format!("new_with_params failed: {e:?}")))?;

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, crate::circuit_layout::batch_lane_vars(&vk.batch_sys))
        .map_err(|e| StepError::Verifier(format!("batch_co init failed: {e:?}")))?;
    sv.run(&batch_co, &proof.batch, &mut t)
        .map_err(|e| StepError::Verifier(format!("batch verify failed: {e:?}")))?;
    sv.run(&vk.keccak_co, &proof.keccak, &mut t)
        .map_err(|e| StepError::Verifier(format!("keccak verify failed: {e:?}")))?;
    sv.run(&vk.canopy_co, &proof.canopy, &mut t)
        .map_err(|e| StepError::Verifier(format!("canopy verify failed: {e:?}")))?;

    let prior_claims = sv.take_claims();
    let dyn_vals = proof.stmt.to_words();
    let uni_co = UnifiedStepCo {
        spec: &vk.spec,
        vk_digest: vk.step_vk_digest,
        dynamic_values: &dyn_vals,
        prior_claims: &prior_claims,
        bound: false,
    };
    sv.run(&uni_co, &proof.unified, &mut t)
        .map_err(|e| StepError::Verifier(format!("unified verify failed: {e:?}")))?;

    sv.finish(&proof.opening, &mut t)
        .map_err(|e| StepError::Verifier(format!("pcs verify failed: {e:?}")))?;
    Ok(())
}

/// Prove a chain-tip `SpineStep` wrapped in a compressed `Ring71` [`SlabOuterLabProof`] (`SPA1`)
/// while verifying a pure-Keccak parent [`SheetpanStepProof`] (or genesis when `parent = None`).
pub fn prove_sheetpan_outerlab_tip(
    vk: &StepVk,
    genesis: &ReceiptChainTip,
    prev: &ReceiptChainTip,
    receipts: &[BushelReceipt; BATCH_LANES],
    parent: Option<&SheetpanStepProof>,
    seed: [u8; 32],
) -> Result<(SheetpanOuterLabTipProof, ReceiptChainTip), StepError> {
    let (stmt, tip, words) = prepare_step_inputs(vk, genesis, prev, receipts, parent)?;

    let outerlab_params = sheetpan_outerlab_params(vk)
        .ok_or_else(|| StepError::Prover("SlabOuterLabParams (Standard128) unsupported for layout".into()))?;
    let mut t = BinTranscript::new(STEP_PROTOCOL_LABEL);
    let mut rng = XofRng::from_seed(seed);
    let stmt_bytes = stmt.to_bytes();

    let mut sp = SlabOuterLabProver::commit(
        outerlab_params,
        vk.layout.clone(),
        words,
        &stmt_bytes,
        &mut rng,
        &mut t,
    )
    .map_err(|e| StepError::Prover(format!("outerlab commit failed: {e:?}")))?;

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, crate::circuit_layout::batch_lane_vars(&vk.batch_sys))
        .map_err(|e| StepError::Prover(format!("batch_co init failed: {e:?}")))?;
    let batch = sp
        .run(&batch_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("outerlab batch prove failed: {e:?}")))?;
    let keccak = sp
        .run(&vk.keccak_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("outerlab keccak prove failed: {e:?}")))?;
    let canopy = sp
        .run(&vk.canopy_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("outerlab canopy prove failed: {e:?}")))?;

    let dyn_vals = stmt.to_words();
    let uni_co = UnifiedStepCo {
        spec: &vk.spec,
        vk_digest: vk.step_vk_digest,
        dynamic_values: &dyn_vals,
        prior_claims: &[],
        bound: false,
    };
    let unified = sp
        .run(&uni_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("outerlab unified prove failed: {e:?}")))?;

    let outerlab = sp
        .open(&mut t)
        .map_err(|e| StepError::Prover(format!("outerlab open failed: {e:?}")))?;

    Ok((SheetpanOuterLabTipProof { stmt, outerlab, batch, keccak, canopy, unified }, tip))
}

/// Verify a compressed `Ring71` [`SheetpanOuterLabTipProof`] (`SPA1`) against the fixed [`StepVk`].
pub fn verify_sheetpan_outerlab_tip(
    vk: &StepVk,
    proof: &SheetpanOuterLabTipProof,
) -> Result<(), StepError> {
    if proof.stmt.step_vk_digest != vk.step_vk_digest {
        return Err(StepError::Verifier("step_vk_digest mismatch".into()));
    }
    let outerlab_params = sheetpan_outerlab_params(vk)
        .ok_or_else(|| StepError::Verifier("SlabOuterLabParams (Standard128) unsupported for layout".into()))?;
    let mut t = BinTranscript::new(STEP_PROTOCOL_LABEL);
    let stmt_bytes = proof.stmt.to_bytes();

    let mut sv = SlabOuterLabVerifier::new(
        outerlab_params,
        vk.layout.clone(),
        &proof.outerlab.root,
        &stmt_bytes,
        &mut t,
    )
    .map_err(|e| StepError::Verifier(format!("outerlab verifier init failed: {e:?}")))?;

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, crate::circuit_layout::batch_lane_vars(&vk.batch_sys))
        .map_err(|e| StepError::Verifier(format!("batch_co init failed: {e:?}")))?;
    sv.run(&batch_co, &proof.batch, &mut t)
        .map_err(|e| StepError::Verifier(format!("outerlab batch verify failed: {e:?}")))?;
    sv.run(&vk.keccak_co, &proof.keccak, &mut t)
        .map_err(|e| StepError::Verifier(format!("outerlab keccak verify failed: {e:?}")))?;
    sv.run(&vk.canopy_co, &proof.canopy, &mut t)
        .map_err(|e| StepError::Verifier(format!("outerlab canopy verify failed: {e:?}")))?;

    let dyn_vals = proof.stmt.to_words();
    let uni_co = UnifiedStepCo {
        spec: &vk.spec,
        vk_digest: vk.step_vk_digest,
        dynamic_values: &dyn_vals,
        prior_claims: &[],
        bound: false,
    };
    sv.run(&uni_co, &proof.unified, &mut t)
        .map_err(|e| StepError::Verifier(format!("outerlab unified verify failed: {e:?}")))?;

    sv.finish(&proof.outerlab, &mut t)
        .map_err(|e| StepError::Verifier(format!("outerlab finish failed: {e:?}")))?;
    Ok(())
}

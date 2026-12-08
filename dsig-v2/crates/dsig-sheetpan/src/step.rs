//! Flat block-wide linear IVC prover, verifier, wire serialization, and optional
//! `SlabAkitaProof` (`SPA1`) chain-tip wrapper. The step it recurses over (called `SpineStep`
//! below) absorbs `BATCH_LANES` conservation receipts into a receipt chain
//! ([`crate::receipt_step`]): each is checked by the Lean-emitted slot circuit and hashed into
//! the chain root on the step's Keccak coprocessor, and each step re-hashes the blocks behind
//! `prev_state` and `genesis_state` to carry the last nullifier, balance, asset and anchor era.

use dsig_binfield::BinTranscript;
use dsig_compress::{SlabAkitaParams, SlabAkitaProof, SlabAkitaProver, SlabAkitaVerifier};
use dsig_field::keccak::{DIGEST_BYTES, Digest};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::GkrProof;
use dsig_slab::self_shout::SelfShoutProof;
use dsig_slab::word_ops::{SimdWordAndCo, SimdWordAndProof};
use dsig_slab::{SlabOpening, SlabProver, SlabVerifier};

use crate::circuit::{StepError, StepVk, synthesize_step_witness};
use crate::circuit_layout::{
    CANOPY_DEPTH, CANOPY_LEAVES, ParentProofInput, STEP_PROTOCOL_LABEL,
};
use crate::receipt_step::{BushelReceipt, ReceiptChainTip, ReceiptStepError, execute_receipt_batch};
use crate::stmt::{BATCH_LANE_VARS, BATCH_LANES, STEP_STMT_BYTES, StepStmt};
use crate::unified::{UnifiedStepCo, UnifiedStepProof};

/// Canonical 4-byte wire tag for [`SheetpanStepProof::to_bytes`].
pub const SHEETPAN_STEP_MAGIC: [u8; 4] = *b"SSP1";
/// Canonical 4-byte wire tag for [`SheetpanAkitaTipProof::to_bytes`].
pub const SHEETPAN_STEP_AKITA_MAGIC: [u8; 4] = *b"SSA1";

/// Pure-Keccak (`BinPcs` + `TurboShake12`) recursive IVC proof for one flat block-wide `SpineStep`.
///
/// Carries the `SlabOpening`, the 4 coprocessor proofs (`SimdWordAndCo`, `KeccakCo`, `SelfShoutCo`,
/// `UnifiedStepCo`), and prover-side Top-`8` Merkle canopy leaves (`canopies`) for child recursive
/// steps. External verification ([`verify_sheetpan_step`]) does not trust or consume `canopies`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanStepProof {
    pub stmt: StepStmt,
    pub opening: SlabOpening,
    pub batch: SimdWordAndProof,
    pub keccak: GkrProof,
    pub canopy: SelfShoutProof,
    pub unified: UnifiedStepProof,
    /// Stage 0 and Stage 1 Top-`8` Merkle canopy leaves (`256` digests each) used when proving the
    /// next recursive step.
    pub canopies: [Vec<Digest>; 2],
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
        SHEETPAN_STEP_MAGIC.len()
            + STEP_STMT_BYTES
            + 5 * 4
            + self.opening.to_bytes().len()
            + self.batch.to_bytes().len()
            + self.keccak.to_bytes().len()
            + self.canopy.to_bytes().len()
            + self.unified.to_bytes().len()
    }

    /// Canonical binary encoding including the prover-side Merkle canopy leaves.
    pub fn to_bytes(&self) -> Vec<u8> {
        let opening_b = self.opening.to_bytes();
        let batch_b = self.batch.to_bytes();
        let keccak_b = self.keccak.to_bytes();
        let canopy_b = self.canopy.to_bytes();
        let unified_b = self.unified.to_bytes();
        let canopy_bytes = (self.canopies[0].len() + self.canopies[1].len()) * DIGEST_BYTES;
        let mut out = Vec::with_capacity(
            SHEETPAN_STEP_MAGIC.len()
                + STEP_STMT_BYTES
                + 7 * 4
                + opening_b.len()
                + batch_b.len()
                + keccak_b.len()
                + canopy_b.len()
                + unified_b.len()
                + canopy_bytes,
        );
        out.extend_from_slice(&SHEETPAN_STEP_MAGIC);
        out.extend_from_slice(&self.stmt.to_bytes());
        for slice in [
            opening_b.as_slice(),
            batch_b.as_slice(),
            keccak_b.as_slice(),
            canopy_b.as_slice(),
            unified_b.as_slice(),
        ] {
            out.extend_from_slice(&(slice.len() as u32).to_le_bytes());
            out.extend_from_slice(slice);
        }
        for c in &self.canopies {
            out.extend_from_slice(&(c.len() as u32).to_le_bytes());
            for d in c {
                out.extend_from_slice(d);
            }
        }
        out
    }

    /// Decode a canonical [`SheetpanStepProof`] produced by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(SHEETPAN_STEP_MAGIC.as_slice())?;
        let (stmt_b, mut rest) = rest.split_at_checked(STEP_STMT_BYTES)?;
        let stmt = StepStmt::from_bytes(stmt_b)?;

        let take_blob = |r: &mut &[u8]| -> Option<Vec<u8>> {
            let (len_b, tail) = r.split_at_checked(4)?;
            let len = u32::from_le_bytes(len_b.try_into().ok()?) as usize;
            let (blob, tail2) = tail.split_at_checked(len)?;
            *r = tail2;
            Some(blob.to_vec())
        };

        let opening = SlabOpening::from_bytes(&take_blob(&mut rest)?)?;
        let batch = SimdWordAndProof::from_bytes(&take_blob(&mut rest)?)?;
        let keccak = GkrProof::from_bytes(&take_blob(&mut rest)?)?;
        let canopy = SelfShoutProof::from_bytes(&take_blob(&mut rest)?)?;
        let unified = UnifiedStepProof::from_bytes(&take_blob(&mut rest)?)?;

        let take_canopy = |r: &mut &[u8]| -> Option<Vec<Digest>> {
            let (len_b, mut tail) = r.split_at_checked(4)?;
            let n = u32::from_le_bytes(len_b.try_into().ok()?) as usize;
            if n > 4096 {
                return None;
            }
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                let (d_b, tail2) = tail.split_at_checked(DIGEST_BYTES)?;
                out.push(d_b.try_into().ok()?);
                tail = tail2;
            }
            *r = tail;
            Some(out)
        };
        let c0 = take_canopy(&mut rest)?;
        let c1 = take_canopy(&mut rest)?;
        if !rest.is_empty() {
            return None;
        }
        Some(Self { stmt, opening, batch, keccak, canopy, unified, canopies: [c0, c1] })
    }
}

/// Compressed `Ring71` `SlabAkitaProof` (`SPA1`) chain-tip proof wrapping one flat `SpineStep`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanAkitaTipProof {
    pub stmt: StepStmt,
    pub akita: SlabAkitaProof,
    pub batch: SimdWordAndProof,
    pub keccak: GkrProof,
    pub canopy: SelfShoutProof,
    pub unified: UnifiedStepProof,
}

impl SheetpanAkitaTipProof {
    /// Canonical binary encoding: `b"SSA1" || stmt || akita || batch || keccak || canopy || unified`.
    pub fn to_bytes(&self, vk: &StepVk) -> Option<Vec<u8>> {
        let akita_params = SlabAkitaParams::for_layout(&vk.layout)?;
        let akita_b = self.akita.to_bytes(&akita_params);
        let batch_b = self.batch.to_bytes();
        let keccak_b = self.keccak.to_bytes();
        let canopy_b = self.canopy.to_bytes();
        let unified_b = self.unified.to_bytes();
        let mut out = Vec::with_capacity(
            SHEETPAN_STEP_AKITA_MAGIC.len()
                + STEP_STMT_BYTES
                + 5 * 4
                + akita_b.len()
                + batch_b.len()
                + keccak_b.len()
                + canopy_b.len()
                + unified_b.len(),
        );
        out.extend_from_slice(&SHEETPAN_STEP_AKITA_MAGIC);
        out.extend_from_slice(&self.stmt.to_bytes());
        for slice in [
            akita_b.as_slice(),
            batch_b.as_slice(),
            keccak_b.as_slice(),
            canopy_b.as_slice(),
            unified_b.as_slice(),
        ] {
            out.extend_from_slice(&(slice.len() as u32).to_le_bytes());
            out.extend_from_slice(slice);
        }
        Some(out)
    }

    /// Decode a canonical [`SheetpanAkitaTipProof`] against `vk`.
    pub fn from_bytes(vk: &StepVk, bytes: &[u8]) -> Option<Self> {
        let akita_params = SlabAkitaParams::for_layout(&vk.layout)?;
        let rest = bytes.strip_prefix(SHEETPAN_STEP_AKITA_MAGIC.as_slice())?;
        let (stmt_b, mut rest) = rest.split_at_checked(STEP_STMT_BYTES)?;
        let stmt = StepStmt::from_bytes(stmt_b)?;

        let take_blob = |r: &mut &[u8]| -> Option<Vec<u8>> {
            let (len_b, tail) = r.split_at_checked(4)?;
            let len = u32::from_le_bytes(len_b.try_into().ok()?) as usize;
            let (blob, tail2) = tail.split_at_checked(len)?;
            *r = tail2;
            Some(blob.to_vec())
        };

        let akita = SlabAkitaProof::from_bytes(&akita_params, &take_blob(&mut rest)?)?;
        let batch = SimdWordAndProof::from_bytes(&take_blob(&mut rest)?)?;
        let keccak = GkrProof::from_bytes(&take_blob(&mut rest)?)?;
        let canopy = SelfShoutProof::from_bytes(&take_blob(&mut rest)?)?;
        let unified = UnifiedStepProof::from_bytes(&take_blob(&mut rest)?)?;
        if !rest.is_empty() {
            return None;
        }
        Some(Self { stmt, akita, batch, keccak, canopy, unified })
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
) -> Result<(StepStmt, ReceiptChainTip, Option<ParentProofInput>), StepError> {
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
    Ok((stmt, tip, parent_input))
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

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, BATCH_LANE_VARS)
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
    let (stmt, tip, parent_input) = prepare_step_inputs(vk, genesis, prev, receipts, parent)?;
    let words = synthesize_step_witness(vk, &stmt, genesis, prev, receipts, parent_input.as_ref())?;
    Ok((prove_sheetpan_step_from_witness(vk, &stmt, words, seed)?, tip))
}

/// Verify a pure-Keccak [`SheetpanStepProof`] against the fixed [`StepVk`].
pub fn verify_sheetpan_step(vk: &StepVk, proof: &SheetpanStepProof) -> Result<(), StepError> {
    if proof.stmt.step_vk_digest != vk.step_vk_digest {
        return Err(StepError::Verifier("step_vk_digest mismatch".into()));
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

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, BATCH_LANE_VARS)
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
    };
    sv.run(&uni_co, &proof.unified, &mut t)
        .map_err(|e| StepError::Verifier(format!("unified verify failed: {e:?}")))?;

    sv.finish(&proof.opening.pcs, &mut t)
        .map_err(|e| StepError::Verifier(format!("pcs verify failed: {e:?}")))?;
    Ok(())
}

/// Prove a chain-tip `SpineStep` wrapped in a compressed `Ring71` [`SlabAkitaProof`] (`SPA1`)
/// while verifying a pure-Keccak parent [`SheetpanStepProof`] (or genesis when `parent = None`).
pub fn prove_sheetpan_akita_tip(
    vk: &StepVk,
    genesis: &ReceiptChainTip,
    prev: &ReceiptChainTip,
    receipts: &[BushelReceipt; BATCH_LANES],
    parent: Option<&SheetpanStepProof>,
    seed: [u8; 32],
) -> Result<(SheetpanAkitaTipProof, ReceiptChainTip), StepError> {
    let (stmt, tip, parent_input) = prepare_step_inputs(vk, genesis, prev, receipts, parent)?;
    let words = synthesize_step_witness(vk, &stmt, genesis, prev, receipts, parent_input.as_ref())?;

    let akita_params = SlabAkitaParams::for_layout(&vk.layout)
        .ok_or_else(|| StepError::Prover("SlabAkitaParams unsupported for layout".into()))?;
    let mut t = BinTranscript::new(STEP_PROTOCOL_LABEL);
    let mut rng = XofRng::from_seed(seed);
    let stmt_bytes = stmt.to_bytes();

    let mut sp = SlabAkitaProver::commit(
        akita_params,
        vk.layout.clone(),
        words,
        &stmt_bytes,
        &mut rng,
        &mut t,
    )
    .map_err(|e| StepError::Prover(format!("akita commit failed: {e:?}")))?;

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Prover(format!("batch_co init failed: {e:?}")))?;
    let batch = sp
        .run(&batch_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("akita batch prove failed: {e:?}")))?;
    let keccak = sp
        .run(&vk.keccak_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("akita keccak prove failed: {e:?}")))?;
    let canopy = sp
        .run(&vk.canopy_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("akita canopy prove failed: {e:?}")))?;

    let dyn_vals = stmt.to_words();
    let uni_co = UnifiedStepCo {
        spec: &vk.spec,
        vk_digest: vk.step_vk_digest,
        dynamic_values: &dyn_vals,
        prior_claims: &[],
    };
    let unified = sp
        .run(&uni_co, &mut rng, &mut t)
        .map_err(|e| StepError::Prover(format!("akita unified prove failed: {e:?}")))?;

    let akita = sp
        .open(&mut t)
        .map_err(|e| StepError::Prover(format!("akita open failed: {e:?}")))?;

    Ok((SheetpanAkitaTipProof { stmt, akita, batch, keccak, canopy, unified }, tip))
}

/// Verify a compressed `Ring71` [`SheetpanAkitaTipProof`] (`SPA1`) against the fixed [`StepVk`].
pub fn verify_sheetpan_akita_tip(
    vk: &StepVk,
    proof: &SheetpanAkitaTipProof,
) -> Result<(), StepError> {
    if proof.stmt.step_vk_digest != vk.step_vk_digest {
        return Err(StepError::Verifier("step_vk_digest mismatch".into()));
    }
    let akita_params = SlabAkitaParams::for_layout(&vk.layout)
        .ok_or_else(|| StepError::Verifier("SlabAkitaParams unsupported for layout".into()))?;
    let mut t = BinTranscript::new(STEP_PROTOCOL_LABEL);
    let stmt_bytes = proof.stmt.to_bytes();

    let mut sv = SlabAkitaVerifier::new(
        akita_params,
        vk.layout.clone(),
        &proof.akita.root,
        &stmt_bytes,
        &mut t,
    )
    .map_err(|e| StepError::Verifier(format!("akita verifier init failed: {e:?}")))?;

    let batch_co = SimdWordAndCo::new(&vk.layout, "batch", &vk.batch_sys, BATCH_LANE_VARS)
        .map_err(|e| StepError::Verifier(format!("batch_co init failed: {e:?}")))?;
    sv.run(&batch_co, &proof.batch, &mut t)
        .map_err(|e| StepError::Verifier(format!("akita batch verify failed: {e:?}")))?;
    sv.run(&vk.keccak_co, &proof.keccak, &mut t)
        .map_err(|e| StepError::Verifier(format!("akita keccak verify failed: {e:?}")))?;
    sv.run(&vk.canopy_co, &proof.canopy, &mut t)
        .map_err(|e| StepError::Verifier(format!("akita canopy verify failed: {e:?}")))?;

    let dyn_vals = proof.stmt.to_words();
    let uni_co = UnifiedStepCo {
        spec: &vk.spec,
        vk_digest: vk.step_vk_digest,
        dynamic_values: &dyn_vals,
        prior_claims: &[],
    };
    sv.run(&uni_co, &proof.unified, &mut t)
        .map_err(|e| StepError::Verifier(format!("akita unified verify failed: {e:?}")))?;

    sv.finish(&proof.akita, &mut t)
        .map_err(|e| StepError::Verifier(format!("akita finish failed: {e:?}")))?;
    Ok(())
}

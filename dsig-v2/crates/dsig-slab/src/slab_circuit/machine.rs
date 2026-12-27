// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hiding machine's two pinned plans. A three-word child uses Chain
//! with canopy paths. A five-word child takes the wallet's Standard128
//! Offchain table as is, including its merged opening encoding.
//! Both use bound word rows and explicit public wiring.

use super::*;
use crate::claim_batch::ClaimView;
use crate::zk::{PlanChoice, cop_mask_slots, resolve_uniform_plan_at};
use dsig_binfield::BinExt192 as E;
use dsig_binfield::pcs::{BinCommitment, OpeningEncoding};
use dsig_field::duplex::{DuplexTap, duplex_tap_cursor, with_duplex_tap};

const PROFILE: BinZkProfile = BinZkProfile::Common128;
const DEST: Destination = Destination::Chain;

fn plan_at<'a, F: MulField>(c: &'a LoadedSlabCircuit, public: &[u64], profile: BinZkProfile, dest: Destination) -> Result<(SlabCircuitPlan<'a, F>, BinPcsParams), SlabCircuitError> {
    let p = c.build_hiding_plan::<F>(public, profile, dest, None)?;
    if !p.mul_cos.is_empty() || !p.shout_cos.is_empty() || !p.arx_cos.is_empty() || !p.call_cos.is_empty() {
        return Err(SlabCircuitError::Unsupported("the hiding machine child requires word rows and public wiring only"));
    }
    let (uniform, _) = resolve_uniform_plan_at::<F>(&p.layout, cop_mask_slots(&p.shapes()), crate::zk::uniform_target(profile), &PlanChoice::Table(dest))
        .map_err(SlabCircuitError::Slab)?;
    let params = if profile == PROFILE { uniform.params.with_encoding(OpeningEncoding::CanopyPaths) } else { uniform.params };
    if params.digest_width().words() != F::WORDS + 1 || params.uses_keccak_merkle()
        || (profile == BinZkProfile::Standard128 && params.encoding != OpeningEncoding::Merged)
    {
        return Err(SlabCircuitError::Unsupported("unexpected tree suite for hiding machine"));
    }
    Ok((p, params))
}

/// Produce the proof for the recursive receiver. This uses the ordinary ZKU1
/// prover including its witness binding, bank-row checks and fresh-root retries.
pub fn prove(
    c: &LoadedSlabCircuit, public: &[u64], witness: &[u64], context: &[u8], rng: &mut XofRng,
) -> Result<SlabCircuitProof<E>, SlabCircuitError> {
    c.prover_check(public, witness)?;
    let (p, params) = plan_at::<E>(c, public, PROFILE, DEST)?;
    prove_on_plan(c, public, witness, context, PROFILE, &PlanChoice::Pinned(params), rng, p, FiberWire::Full)
}

/// The verified transcript and the opening's first absorbed word and drawn block.
pub struct Recording {
    pub tap: DuplexTap,
    pub params: BinPcsParams,
    pub header_words: usize,
    pub lanes: usize,
    pub blocks: usize,
}

/// Verify from the expected circuit, public words and context. Capture just this
/// duplex, starting after the plan is built. Never record a prover or its pads.
pub fn record(
    c: &LoadedSlabCircuit, public: &[u64], context: &[u8], proof: &SlabCircuitProof<E>,
) -> Result<Recording, SlabCircuitError> {
    record_at(c, public, context, proof, PROFILE, DEST)
}

/// Record the same Offchain verification the browser spend binds. Do not
/// change the opening encoding, even when paths will be expanded for the VM.
pub fn record320(
    c: &LoadedSlabCircuit, public: &[u64], context: &[u8], proof: &SlabCircuitProof<BinExt>,
) -> Result<Recording, SlabCircuitError> {
    record_at(c, public, context, proof, BinZkProfile::Standard128, Destination::Offchain)
}

fn record_at<F: MulField>(
    c: &LoadedSlabCircuit, public: &[u64], context: &[u8], proof: &SlabCircuitProof<F>, profile: BinZkProfile, dest: Destination,
) -> Result<Recording, SlabCircuitError> {
    let (p, params) = plan_at::<F>(c, public, profile, dest)?;
    if !proof.mul_proofs.is_empty() || !proof.shout_proofs.is_empty() || !proof.arx_proofs.is_empty() || !proof.call_proofs.is_empty() {
        return Err(SlabCircuitError::ProofShape);
    }
    let statement = c.statement_bytes(public, context);
    let (position, tap) = with_duplex_tap(|| -> Result<_, SlabCircuitError> {
        let mut t = BinTranscript::new(TRANSCRIPT_TAG);
        let mut v = ZkSlabVerifier::<F>::new_for_opening(
            p.layout.clone(), &p.shapes(), &proof.opening, &statement, profile, &PlanChoice::Pinned(params.clone()), &mut t,
        ).map_err(SlabCircuitError::Slab)?;
        let header_words = duplex_tap_cursor().0 + t.pending_len();
        v.run_hidden(&p.word_co, &proof.and_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
        v.run_hidden(&p.wiring.explicit().over::<F>(), &proof.wiring_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
        v.finish_slab(&proof.opening, &mut t).map_err(SlabCircuitError::Slab)?;
        t.align();
        Ok(header_words)
    });
    let header_words = position?;
    // One lane array, four elements per fold, inner roots, final polynomial,
    // two elements per tail round, then the grinding nonce.
    let tail = F::WORDS * (64 + 4 * params.total_folds() + (1 << params.final_vars) + 1 + 2 * params.final_vars)
        + params.digest_width().words() * (params.fold_schedule.len() - 1) + 1;
    let lanes = tap.absorbed.len().checked_sub(tail).ok_or(SlabCircuitError::ProofShape)?;
    let blocks = tap.squeezed.len().checked_sub(1 + params.word_vars + (1 + params.queries).div_ceil(17)).ok_or(SlabCircuitError::ProofShape)?;
    if !tap.calls.iter().enumerate().all(|(i, c)| c.reset == (i == 0)) || lanes <= header_words {
        return Err(SlabCircuitError::ProofShape);
    }
    Ok(Recording { tap, params, header_words, lanes, blocks })
}

/// Input to the Lean families. No witness, proof, public value or transcript
/// challenge is needed to register a circuit. Slots refer to the reserved
/// layout, bank words to code order (the row is moved to the low bits).
pub struct Shape {
    pub params: BinPcsParams,
    pub header: Vec<u64>,
    pub public_at: usize,
    pub products: Vec<u64>,
    pub linear: Vec<u64>,
    pub wiring: Vec<u64>,
    pub public_runs: Vec<u64>,
    pub tiling: Vec<u64>,
    pub bank: Vec<u64>,
}

/// The context length is part of the pinned ABI. The parent's outputs are the
/// public words followed by the little-endian, zero-padded context words.
pub fn shape(c: &LoadedSlabCircuit, context_bytes: usize) -> Result<Shape, SlabCircuitError> {
    shape_at::<E>(c, context_bytes, PROFILE, DEST)
}

/// Registration for an existing Standard128 Offchain proof.
pub fn shape320(c: &LoadedSlabCircuit, context_bytes: usize) -> Result<Shape, SlabCircuitError> {
    shape_at::<BinExt>(c, context_bytes, BinZkProfile::Standard128, Destination::Offchain)
}

fn shape_at<F: MulField>(c: &LoadedSlabCircuit, context_bytes: usize, profile: BinZkProfile, dest: Destination) -> Result<Shape, SlabCircuitError> {
    let public = vec![0; c.pub_io_words.len()];
    let (p, params) = plan_at::<F>(c, &public, profile, dest)?;
    let shapes = p.shapes();
    let slots = cop_mask_slots(&shapes);
    let (u, reserved) = resolve_uniform_plan_at::<F>(&p.layout, slots, crate::zk::uniform_target(profile), &PlanChoice::Pinned(params.clone()))
        .map_err(SlabCircuitError::Slab)?;
    let masks = slots + 2 * params.bit_vars;
    let mut header = Vec::new();
    let mut h = crate::hidden::PublicHeader::recording(&mut header);
    h.absorb_word(b"format", dsig_binfield::transcript::FORMAT_WORD);
    h.absorb_header(b"context", TRANSCRIPT_TAG);
    let statement = c.statement_bytes(&public, &vec![0; context_bytes]);
    let root = BinCommitment { root: [0; dsig_binfield::merkle::BIN_DIGEST_BYTES] };
    header.extend(crate::zk::uniform_statement_words(&u, &shapes, masks, &statement, &p.layout, profile, &root));
    // After the statement are the profile and the root.
    let public_at = header.len() - 1 - params.digest_width().words() - statement.len() / 8 + STATEMENT_TAG_WORDS + 7 + 1;
    let rows = c.split_rows()?;
    Ok(Shape {
        params, header, public_at, products: rows.prod.machine_rows(), linear: rows.lin.machine_rows(),
        wiring: p.wiring.transparent_shape(&p.layout),
        public_runs: c.pub_io_runs().into_iter().map(|(_, n)| n as u64).collect(),
        tiling: reserved.shape_words(),
        bank: (0..reserved.bank_words()).map(|i| u.code_index(reserved.bank_word_index(i)) as u64).collect(),
    })
}

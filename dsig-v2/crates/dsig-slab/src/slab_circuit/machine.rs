// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hiding children of TransparentMachine. Both ends select the Chain hiding row of
//! Common128 and bind CanopyPaths *before* drawing anything. The ordinary merged
//! proof is a different statement and cannot be converted after proving.
//!
//! The families here cover the bound word system (including uniform blocks) and
//! explicit public wiring. Refuse any additional run, even if its proof is missing.

use super::*;
use crate::claim_batch::ClaimView;
use crate::zk::{PlanChoice, cop_mask_slots, resolve_uniform_plan_at};
use dsig_binfield::BinExt192 as E;
use dsig_binfield::pcs::{BinCommitment, OpeningEncoding};
use dsig_field::duplex::{DuplexTap, duplex_tap_cursor, with_duplex_tap};

const PROFILE: BinZkProfile = BinZkProfile::Common128;
const DEST: Destination = Destination::Chain;

fn plan<'a>(c: &'a LoadedSlabCircuit, public: &[u64]) -> Result<(SlabCircuitPlan<'a, E>, BinPcsParams), SlabCircuitError> {
    let p = c.build_hiding_plan::<E>(public, PROFILE, DEST, None)?;
    if !p.mul_cos.is_empty() || !p.shout_cos.is_empty() || !p.arx_cos.is_empty() || !p.call_cos.is_empty() {
        return Err(SlabCircuitError::Unsupported("the hiding machine child requires word rows and public wiring only"));
    }
    let (uniform, _) = resolve_uniform_plan_at::<E>(&p.layout, cop_mask_slots(&p.shapes()), BinTarget::Common128, &PlanChoice::Table(DEST))
        .map_err(SlabCircuitError::Slab)?;
    let params = uniform.params.with_encoding(OpeningEncoding::CanopyPaths);
    if params.digest_width().words() != 4 || params.uses_keccak_merkle() {
        return Err(SlabCircuitError::Unsupported("the machine reads 32-byte TurboSHAKE trees"));
    }
    Ok((p, params))
}

/// Produce the proof for the recursive receiver. This uses the ordinary ZKU1
/// prover including its witness binding, bank-row checks and fresh-root retries.
pub fn prove(
    c: &LoadedSlabCircuit, public: &[u64], witness: &[u64], context: &[u8], rng: &mut XofRng,
) -> Result<SlabCircuitProof<E>, SlabCircuitError> {
    c.prover_check(public, witness)?;
    let (p, params) = plan(c, public)?;
    prove_on_plan(c, public, witness, context, PROFILE, &PlanChoice::Pinned(params), rng, p)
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
    let (p, params) = plan(c, public)?;
    if !proof.mul_proofs.is_empty() || !proof.shout_proofs.is_empty() || !proof.arx_proofs.is_empty() || !proof.call_proofs.is_empty() {
        return Err(SlabCircuitError::ProofShape);
    }
    let statement = c.statement_bytes(public, context);
    let (position, tap) = with_duplex_tap(|| -> Result<_, SlabCircuitError> {
        let mut t = BinTranscript::new(TRANSCRIPT_TAG);
        let mut v = ZkSlabVerifier::<E>::new_for_opening(
            p.layout.clone(), &p.shapes(), &proof.opening, &statement, PROFILE, &PlanChoice::Pinned(params.clone()), &mut t,
        ).map_err(SlabCircuitError::Slab)?;
        let header_words = duplex_tap_cursor().0 + t.pending_len();
        v.run_hidden(&p.word_co, &proof.and_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
        v.run_hidden(&p.wiring.explicit().over::<E>(), &proof.wiring_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
        v.finish_slab(&proof.opening, &mut t).map_err(SlabCircuitError::Slab)?;
        t.align();
        Ok(header_words)
    });
    let header_words = position?;
    // One lane array, four elements per fold, inner roots, final polynomial,
    // two elements per tail round, then the grinding nonce.
    let tail = 3 * (64 + 4 * params.total_folds() + (1 << params.final_vars) + 1 + 2 * params.final_vars)
        + 4 * (params.fold_schedule.len() - 1) + 1;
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
    let public = vec![0; c.pub_io_words.len()];
    let (p, params) = plan(c, &public)?;
    let shapes = p.shapes();
    let slots = cop_mask_slots(&shapes);
    let (u, reserved) = resolve_uniform_plan_at::<E>(&p.layout, slots, BinTarget::Common128, &PlanChoice::Pinned(params.clone()))
        .map_err(SlabCircuitError::Slab)?;
    let masks = slots + 2 * params.bit_vars;
    let mut header = Vec::new();
    let mut h = crate::hidden::PublicHeader::recording(&mut header);
    h.absorb_word(b"format", dsig_binfield::transcript::FORMAT_WORD);
    h.absorb_header(b"context", TRANSCRIPT_TAG);
    let statement = c.statement_bytes(&public, &vec![0; context_bytes]);
    let root = BinCommitment { root: [0; dsig_binfield::merkle::BIN_DIGEST_BYTES] };
    header.extend(crate::zk::uniform_statement_words(&u, &shapes, masks, &statement, &p.layout, PROFILE, &root));
    // After the statement are the profile and four words of root.
    let public_at = header.len() - 5 - statement.len() / 8 + STATEMENT_TAG_WORDS + 7 + 1;
    let rows = c.split_rows()?;
    Ok(Shape {
        params, header, public_at, products: rows.prod.machine_rows(), linear: rows.lin.machine_rows(),
        wiring: p.wiring.transparent_shape(&p.layout),
        public_runs: c.pub_io_runs().into_iter().map(|(_, n)| n as u64).collect(),
        tiling: reserved.shape_words(),
        bank: (0..reserved.bank_words()).map(|i| u.code_index(reserved.bank_word_index(i)) as u64).collect(),
    })
}

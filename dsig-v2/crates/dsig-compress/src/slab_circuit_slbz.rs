//! Universal end-to-end zero-knowledge `SLBZ` v2 (`Ring243` Tier-0 + `Ring71` `LNP-Lite` +
//! `OuterLab`) prover and verifier for arbitrary Lean-emitted `SLBC` v1/v2 circuits
//! ([`LoadedSlabCircuit`]).
//!
//! Connects the single-source [`LoadedSlabCircuit`] lowering in `dsig-slab` (`WordAndCo`,
//! `IntMulCo`, tuple-batched `SelfShoutCo`, and `Wiring` via `run_hidden`, zero `b = 1` blinding
//! half) directly to [`ZkSlabLaBinius71Prover`] / [`ZkSlabLaBinius71Verifier`].

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::ring71::SecurityTier;
use dsig_slab::hidden::HiddenProof;
use dsig_slab::intmul::{IntMulError, IntMulProof};
use dsig_slab::self_shout::{SelfShoutError, SelfShoutProof};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SLAB_CIRCUIT_TRANSCRIPT_TAG, SlabCircuitError, decode_coprocessor_proofs,
    encode_coprocessor_proofs,
};
use dsig_slab::wiring::{WiringError, WiringProof};
use dsig_slab::word_ops::{WordAndProof, WordOpsError};

use crate::labinius71::{
    LaBinius71Error, SlabLaBinius71ZkParams, SlabLaBinius71ZkProof, ZkSlabLaBinius71Error,
    ZkSlabLaBinius71Prover, ZkSlabLaBinius71Verifier, slbz_cop_bits_len,
};

/// Canonical 4-byte wire magic prefix for [`SlabCircuitSlbzProof::to_bytes`].
pub const SLAB_CIRCUIT_SLBZ_MAGIC: [u8; 4] = *b"SLZ2";

const SLAB_CIRCUIT_SLBZ_DOMAIN: &[u8] = b"dsig-compress/slab-circuit-slbz/v2";
const MAX_SLBZ_PROVE_ATTEMPTS: usize = 16;

/// Errors returned by [`prove_slab_circuit_slbz_v2`] and [`verify_slab_circuit_slbz_v2`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabCircuitSlbzError {
    Circuit(SlabCircuitError),
    /// The proof's security tier does not match the verifier's required [`SecurityTier`].
    TierMismatch,
    /// The proof does not match the circuit's coprocessor shape.
    ProofShape,
    WordOps(WordOpsError),
    IntMul(IntMulError),
    Shout(SelfShoutError),
    Wiring(WiringError),
    Slab(ZkSlabLaBinius71Error<core::convert::Infallible>),
}

impl From<SlabCircuitError> for SlabCircuitSlbzError {
    fn from(e: SlabCircuitError) -> Self {
        Self::Circuit(e)
    }
}

fn map_slab_err<E>(
    e: ZkSlabLaBinius71Error<E>,
    co: impl FnOnce(E) -> SlabCircuitSlbzError,
) -> SlabCircuitSlbzError {
    SlabCircuitSlbzError::Slab(match e {
        ZkSlabLaBinius71Error::Coprocessor(inner) => return co(inner),
        ZkSlabLaBinius71Error::TableSize => ZkSlabLaBinius71Error::TableSize,
        ZkSlabLaBinius71Error::ClaimShape => ZkSlabLaBinius71Error::ClaimShape,
        ZkSlabLaBinius71Error::Commitment => ZkSlabLaBinius71Error::Commitment,
        ZkSlabLaBinius71Error::Masks => ZkSlabLaBinius71Error::Masks,
        ZkSlabLaBinius71Error::Slbz(x) => ZkSlabLaBinius71Error::Slbz(x),
    })
}

/// Byte breakdown of a [`SlabCircuitSlbzProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabCircuitSlbzBytes {
    pub and_proof: usize,
    /// All multiplication proofs, one per row shape of the circuit.
    pub mul_proofs: usize,
    pub shout_proofs: usize,
    pub wiring_proof: usize,
    pub slbz_opening: usize,
    /// Total canonical wire bytes of [`SlabCircuitSlbzProof::to_bytes`].
    pub wire_total: usize,
}

impl SlabCircuitSlbzBytes {
    /// Sum of logical proof parts (coprocessor proofs + canonical `SLBZ` v2 opening).
    pub fn total(&self) -> usize {
        self.and_proof + self.mul_proofs + self.shout_proofs + self.wiring_proof + self.slbz_opening
    }
}

fn hidden_word_bytes(p: &HiddenProof<WordAndProof>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

fn hidden_mul_bytes(p: &HiddenProof<IntMulProof>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

fn hidden_shout_bytes(p: &HiddenProof<SelfShoutProof>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

fn hidden_wiring_bytes(p: &HiddenProof<WiringProof>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

/// End-to-end zero-knowledge proof that some private witness satisfies a [`LoadedSlabCircuit`]
/// for a public `pub_io` and `context`, with the bit-table and coprocessor pad bank discharged
/// by a single `SLBZ` v2 (`Ring243` + `Ring71` `LNP-Lite` + `OuterLab`) proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabCircuitSlbzProof {
    pub tier: SecurityTier,
    pub and_proof: HiddenProof<WordAndProof>,
    pub mul_proofs: Vec<HiddenProof<IntMulProof>>,
    pub shout_proofs: Vec<HiddenProof<SelfShoutProof>>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: SlabLaBinius71ZkProof,
}

impl SlabCircuitSlbzProof {
    /// Compute the exact [`SlabCircuitSlbzBytes`] breakdown under `params`.
    pub fn bytes(&self, params: &SlabLaBinius71ZkParams) -> SlabCircuitSlbzBytes {
        let opening_bytes = self.opening.bytes(params).total();
        let wire_total = self.to_bytes(params).len();
        SlabCircuitSlbzBytes {
            and_proof: hidden_word_bytes(&self.and_proof),
            mul_proofs: self.mul_proofs.iter().map(hidden_mul_bytes).sum(),
            shout_proofs: self.shout_proofs.iter().map(hidden_shout_bytes).sum(),
            wiring_proof: hidden_wiring_bytes(&self.wiring_proof),
            slbz_opening: opening_bytes,
            wire_total,
        }
    }

    /// Logical proof size in bytes (coprocessor proofs plus the canonical `SLBZ` v2 opening bytes).
    pub fn byte_len(&self, params: &SlabLaBinius71ZkParams) -> usize {
        hidden_word_bytes(&self.and_proof)
            + self.mul_proofs.iter().map(hidden_mul_bytes).sum::<usize>()
            + self.shout_proofs.iter().map(hidden_shout_bytes).sum::<usize>()
            + hidden_wiring_bytes(&self.wiring_proof)
            + self.opening.bytes(params).total()
    }

    /// Canonical binary encoding `b"SLZ2" | tier | coprocessor_proofs | u32_le(opening.len) | opening`.
    pub fn to_bytes(&self, params: &SlabLaBinius71ZkParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len(params) + 64);
        out.extend_from_slice(&SLAB_CIRCUIT_SLBZ_MAGIC);
        out.push(self.tier as u8);
        encode_coprocessor_proofs(
            &self.and_proof,
            &self.mul_proofs,
            &self.shout_proofs,
            &self.wiring_proof,
            &mut out,
        );
        let opening = self.opening.to_bytes(params);
        out.extend_from_slice(&(opening.len() as u32).to_le_bytes());
        out.extend_from_slice(&opening);
        out
    }

    /// Decode a canonical `SLZ2` proof for `params`; returns `None` on bad magic, tier mismatch
    /// against `params.shape.tier`, truncation, non-canonical opening, or trailing bytes.
    pub fn from_bytes(params: &SlabLaBinius71ZkParams, bytes: &[u8]) -> Option<Self> {
        params.check().ok()?;
        let rest = bytes.strip_prefix(SLAB_CIRCUIT_SLBZ_MAGIC.as_slice())?;
        let (&tier_byte, rest) = rest.split_first()?;
        let tier = SecurityTier::from_u8(tier_byte)?;
        if tier != params.shape.tier {
            return None;
        }
        let (and_proof, mul_proofs, shout_proofs, wiring_proof, rest) = decode_coprocessor_proofs(rest)?;
        let (len_b, rest) = rest.split_first_chunk::<4>()?;
        let open_len = u32::from_le_bytes(*len_b) as usize;
        if rest.len() != open_len {
            return None;
        }
        let opening = SlabLaBinius71ZkProof::from_bytes(params, rest)?;
        Some(Self { tier, and_proof, mul_proofs, shout_proofs, wiring_proof, opening })
    }
}

/// `SLBZ` v2 runs the word, multiplication, lookup and wiring coprocessors only: a `SLAX` circuit's
/// arx blocks and an `SLCL` circuit's call blocks would go unchecked, so such a circuit is refused.
fn refuse_arx(plan: &dsig_slab::slab_circuit::SlabCircuitPlan<'_>) -> Result<(), SlabCircuitSlbzError> {
    if plan.arx_cos.is_empty() && plan.call_cos.is_empty() {
        Ok(())
    } else {
        Err(SlabCircuitSlbzError::Circuit(SlabCircuitError::Unsupported("SLBZ v2 runs no arx or call blocks")))
    }
}

/// Derive (and cache in `OnceLock`) the `SLBZ` v2 parameters for `circuit` at `tier`.
pub fn slab_circuit_slbz_params(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    tier: SecurityTier,
) -> Result<SlabLaBinius71ZkParams, SlabCircuitSlbzError> {
    let plan = circuit.build_plan(pub_io)?;
    let cop_bits = slbz_cop_bits_len(&plan.hidden_shapes());
    SlabLaBinius71ZkParams::with_tier_and_cop_bits(plan.layout.bit_vars(), cop_bits, tier)
        .ok_or(SlabCircuitSlbzError::Slab(ZkSlabLaBinius71Error::Slbz(LaBinius71Error::Shape)))
}

/// Prove `SlabCircuit.Sat pub_io witness` for any Lean-emitted `SLBC` v1/v2 circuit in end-to-end
/// zero knowledge under `SLBZ` v2 (`Ring243` Tier-0 + `Ring71` `LNP-Lite` + `OuterLab`).
pub fn prove_slab_circuit_slbz_v2(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    tier: SecurityTier,
    rng: &mut XofRng,
) -> Result<SlabCircuitSlbzProof, SlabCircuitSlbzError> {
    circuit.check_witness(pub_io, witness)?;
    let plan = circuit.build_plan(pub_io)?;
    refuse_arx(&plan)?;
    let shapes = plan.hidden_shapes();
    let statement = circuit.statement_bytes(pub_io, context);

    let mut last_err: Option<LaBinius71Error> = None;
    for _ in 0..MAX_SLBZ_PROVE_ATTEMPTS {
        let data = circuit.fill_table_words(&plan, witness, &statement, rng);
        let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
        t.absorb_small(SLAB_CIRCUIT_SLBZ_DOMAIN, &[tier as u8]);
        let mut prover = ZkSlabLaBinius71Prover::commit(
            plan.layout.clone(),
            &data,
            &shapes,
            &statement,
            tier,
            rng,
            &mut t,
        )
        .map_err(SlabCircuitSlbzError::Slab)?;
        let and_proof = prover
            .run_hidden(&plan.word_co, rng, &mut t)
            .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::WordOps))?;
        let mut mul_proofs = Vec::with_capacity(plan.mul_cos.len());
        for mul in &plan.mul_cos {
            mul_proofs.push(
                prover
                    .run_hidden(mul, rng, &mut t)
                    .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::IntMul))?,
            );
        }
        let mut shout_proofs = Vec::with_capacity(plan.shout_cos.len());
        for co in &plan.shout_cos {
            shout_proofs.push(
                prover
                    .run_hidden(co, rng, &mut t)
                    .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::Shout))?,
            );
        }
        let wiring_proof = prover
            .run_hidden(&plan.wiring, rng, &mut t)
            .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::Wiring))?;
        match prover.open(rng, &mut t) {
            Ok(opening) => {
                return Ok(SlabCircuitSlbzProof {
                    tier,
                    and_proof,
                    mul_proofs,
                    shout_proofs,
                    wiring_proof,
                    opening,
                });
            }
            Err(ZkSlabLaBinius71Error::Slbz(err @ LaBinius71Error::ParityMaskRejected)) => {
                last_err = Some(err);
                continue;
            }
            Err(e) => return Err(SlabCircuitSlbzError::Slab(e)),
        }
    }
    Err(SlabCircuitSlbzError::Slab(ZkSlabLaBinius71Error::Slbz(
        last_err.unwrap_or(LaBinius71Error::ParityMaskRejected),
    )))
}

/// Verify a [`SlabCircuitSlbzProof`] against the pinned `SLBC` v1/v2 `circuit`, public `pub_io`,
/// `context`, and required [`SecurityTier`].
pub fn verify_slab_circuit_slbz_v2(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    tier: SecurityTier,
    proof: &SlabCircuitSlbzProof,
) -> Result<(), SlabCircuitSlbzError> {
    if proof.tier != tier {
        return Err(SlabCircuitSlbzError::TierMismatch);
    }
    let plan = circuit.build_plan(pub_io)?;
    refuse_arx(&plan)?;
    if proof.mul_proofs.len() != plan.mul_cos.len() || proof.shout_proofs.len() != plan.shout_cos.len() {
        return Err(SlabCircuitSlbzError::ProofShape);
    }
    let shapes = plan.hidden_shapes();
    let statement = circuit.statement_bytes(pub_io, context);
    let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
    t.absorb_small(SLAB_CIRCUIT_SLBZ_DOMAIN, &[tier as u8]);
    let mut verifier = ZkSlabLaBinius71Verifier::new(
        plan.layout.clone(),
        &shapes,
        &proof.opening,
        &statement,
        tier,
        &mut t,
    )
    .map_err(SlabCircuitSlbzError::Slab)?;
    verifier
        .run_hidden(&plan.word_co, &proof.and_proof, &mut t)
        .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::WordOps))?;
    for (mul, mul_proof) in plan.mul_cos.iter().zip(&proof.mul_proofs) {
        verifier
            .run_hidden(mul, mul_proof, &mut t)
            .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::IntMul))?;
    }
    for (co, shout_proof) in plan.shout_cos.iter().zip(&proof.shout_proofs) {
        verifier
            .run_hidden(co, shout_proof, &mut t)
            .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::Shout))?;
    }
    verifier
        .run_hidden(&plan.wiring, &proof.wiring_proof, &mut t)
        .map_err(|e| map_slab_err(e, SlabCircuitSlbzError::Wiring))?;
    verifier
        .finish(&proof.opening, &mut t)
        .map_err(SlabCircuitSlbzError::Slab)
}

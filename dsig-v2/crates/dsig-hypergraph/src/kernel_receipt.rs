//! Receipts for pinned kernels: what a verifier keeps after a kernel ran, and what it checks.
//!
//! A *kernel* is a Lean-lowered circuit together with what it was lowered from, named by one
//! 32-byte digest:
//!
//! * [`RegionKernel`]: a [`Region`] (a Catena kernel `dsig-catena` lowered, a Pancake function, a
//!   catgrad box) at fixed input widths and its `Optic + Shout` circuit;
//! * [`ChainKernel`]: the SGD step and chain link of a hypergraph `f: W ++ x -> y`.
//!
//! Both are obtained through [`crate::dsigc::call`], so a kernel in a pin bundle
//! ([`crate::dsigc::KERNEL_PINS_CBOR`], [`crate::dsigc::install_pins`]) is built, proved and
//! verified with no compiler process.
//!
//! * [`HypergraphComputeReceipt`]: `outputs = kernel(inputs)` on public inputs, one
//!   `Optic + Shout + WHIR` proof, with the [`CoeffectCertificate`] of the region (every word
//!   stays inside the proof regime, by the `Usage × WidthGrade` checker).
//! * [`ChainedLearningReceipt`]: `K` SGD steps `C(W_0) -> ... -> C(W_K)` on public examples with
//!   public losses; the weights stay committed.
//!
//! Every proof is bound to the kernel digest and to a caller-chosen `context` (for a tool call,
//! the commitment of the continuation it answers), so a receipt for one kernel or one context
//! does not verify for another.

use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
/// Canonical WHIR components carried by the receipts in this module.
pub use dsig_whir::{Commitment, WhirProof};

use crate::chained_training::{
    CarriedReveal, CarriedWeights, ChainError, DischargedEpisodeCount, SegmentCarry, ChainProof, ChainStep, Example, Reveal, SegmentProof, chain_step,
    prove_carried_reveal, prove_chain, prove_chain_segment, verify_carried_reveal, verify_chain, verify_chain_segment,
};
use crate::coeffects::{Coeffect, CoeffectError, check_region_coeffects};
use crate::open_hypergraph::OpenHypergraph;
use crate::optic_adjoint::AdjointError;
use crate::pancake_catena_weld::{
    MAX_PROOF_BITS, ProofSpec, Region, RegionCircuit, RegionProof, Ty, Val, WeldError, lower_region_to_circuit, prove_region,
    region_lean_term, region_of_lean_term, verify_region,
};

/// The name of a kernel: [`RegionKernel::digest`] or [`ChainKernel::digest`].
pub type KernelDigest = [u8; 32];

/// `TurboSHAKE256` over a label and length-prefixed parts.
pub(crate) fn digest32(label: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(8 + label.len() + parts.iter().map(|p| 8 + p.len()).sum::<usize>());
    buf.extend_from_slice(&(label.len() as u64).to_le_bytes());
    buf.extend_from_slice(label);
    for p in parts {
        buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, 0x21, &mut out);
    out
}

fn vals_bytes(vals: &[Val]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + vals.len() * 9);
    out.extend_from_slice(&(vals.len() as u64).to_le_bytes());
    for v in vals {
        match v {
            Val::W(w) => {
                out.push(0);
                out.extend_from_slice(&w.to_le_bytes());
            }
            Val::F(f) => {
                out.push(1);
                out.extend_from_slice(&f.to_bytes());
            }
        }
    }
    out
}

fn fps_bytes(vals: &[Fp]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + vals.len() * 8);
    out.extend_from_slice(&(vals.len() as u64).to_le_bytes());
    for v in vals {
        out.extend_from_slice(&v.to_bytes());
    }
    out
}

fn tys_bytes(tys: &[Ty]) -> Vec<u8> {
    tys.iter().map(|t| *t as u8).collect()
}

fn bits_bytes(bits: impl Iterator<Item = Option<u32>>) -> Vec<u8> {
    let mut out = Vec::new();
    for b in bits {
        match b {
            Some(b) => {
                out.push(1);
                out.extend_from_slice(&b.to_le_bytes());
            }
            None => out.push(0),
        }
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptError {
    /// The receipt names another kernel.
    Kernel,
    /// No pinned exchange of that name, or it is not a region term.
    Name,
    /// The region or its lowering was refused, or the `Optic + Shout` proof does not verify.
    Region(WeldError),
    /// The chain step could not be built.
    Step(AdjointError),
    /// The chain proof does not verify.
    Chain(ChainError),
    /// The region has no coeffect certificate at these grades, or the receipt's is not the one
    /// the checker computes.
    Coeffect(Option<CoeffectError>),
}

impl core::fmt::Display for ReceiptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Kernel => write!(f, "the receipt names another kernel"),
            Self::Name => write!(f, "no pinned region of that name"),
            Self::Region(e) => write!(f, "region kernel: {e:?}"),
            Self::Step(e) => write!(f, "chain step: {e:?}"),
            Self::Chain(e) => write!(f, "chain proof: {e:?}"),
            Self::Coeffect(Some(e)) => write!(f, "coeffects: {e}"),
            Self::Coeffect(None) => write!(f, "the coeffect certificate is not the checker's"),
        }
    }
}

impl std::error::Error for ReceiptError {}

impl From<WeldError> for ReceiptError {
    fn from(e: WeldError) -> Self {
        Self::Region(e)
    }
}

impl From<ChainError> for ReceiptError {
    fn from(e: ChainError) -> Self {
        Self::Chain(e)
    }
}

/// The transcript of a receipt: the kernel and the context it answers, absorbed before anything
/// the prover sends.
fn receipt_transcript(protocol: &[u8], kernel: &KernelDigest, context: &[u8]) -> Transcript {
    let mut t = Transcript::new(protocol);
    t.absorb(b"kernel", kernel);
    t.absorb(b"context", context);
    t
}

// ---------------------------------------------------------------------------------------------
// Region kernels: Optic + Shout
// ---------------------------------------------------------------------------------------------

/// A region at fixed input widths with its Lean-lowered circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionKernel {
    pub region: Region,
    pub spec: ProofSpec,
    pub circuit: RegionCircuit,
}

impl RegionKernel {
    /// The kernel of `region` at the widths of `spec`: its circuit comes from the pin bundle, or
    /// from the compiler when the region is not pinned.
    pub fn new(region: Region, spec: ProofSpec) -> Result<Self, ReceiptError> {
        let circuit = lower_region_to_circuit(&region, &spec)?;
        Ok(Self { region, spec, circuit })
    }

    /// The kernel of the region a Lean term denotes ([`region_lean_term`]'s form).
    pub fn from_lean_term(term: &str, spec: ProofSpec) -> Result<Self, ReceiptError> {
        Self::new(region_of_lean_term(term)?, spec)
    }

    /// The kernel of the pinned exchange called `name` whose response is a region term (a Catena
    /// lowering `dsig-catena` named when the bundle was written).
    pub fn pinned(name: &str, spec: ProofSpec) -> Result<Self, ReceiptError> {
        let (_, _, response) = crate::dsigc::pinned_by_name(name).ok_or(ReceiptError::Name)?;
        let Some(dsig_field::dcbor::Cbor::Text(term)) = dsig_field::dcbor::decode(&response) else {
            return Err(ReceiptError::Name);
        };
        Self::from_lean_term(core::str::from_utf8(&term).map_err(|_| ReceiptError::Name)?, spec)
    }

    /// The digest of the region's Lean term, its input widths and its circuit with every type and
    /// width the verifier reads claims by.
    pub fn digest(&self) -> KernelDigest {
        let c = &self.circuit;
        digest32(
            b"dsig.kernel.region.v1",
            &[
                region_lean_term(&self.region).as_bytes(),
                &bits_bytes(self.spec.input_bits.iter().map(|b| Some(*b))),
                &c.hg.canonical_bytes(),
                &(c.n_public as u64).to_le_bytes(),
                &(c.n_outputs as u64).to_le_bytes(),
                &tys_bytes(&c.input_tys),
                &tys_bytes(&c.output_tys),
                &bits_bytes(c.output_bits.iter().copied()),
            ],
        )
    }

    /// The grades the certificate declares for the inputs: a word input may be used any number
    /// of times and is as wide as its declared width; a field or index input is graded as a
    /// field element.
    pub fn input_grades(&self) -> Vec<Coeffect> {
        self.region
            .inputs
            .iter()
            .zip(&self.spec.input_bits)
            .map(|(t, b)| match t {
                Ty::Word => Coeffect::unrestricted(*b),
                Ty::Field | Ty::Index => Coeffect::unrestricted_field(),
            })
            .collect()
    }

    /// The certificate of the region at [`Self::input_grades`] and the proof regime's budget.
    pub fn coeffect(&self) -> Result<CoeffectCertificate, ReceiptError> {
        CoeffectCertificate::check(&self.region, self.input_grades(), MAX_PROOF_BITS)
    }
}

/// The result of the decidable `Usage × WidthGrade` checker on a region: at `input_grades`, every
/// wire stays within `budget` bits and no affine input is used twice; `output_grades` are the
/// grades it computes for the outputs. A verifier reruns the checker ([`Self::holds_for`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoeffectCertificate {
    pub input_grades: Vec<Coeffect>,
    pub budget: u32,
    pub output_grades: Vec<Coeffect>,
}

impl CoeffectCertificate {
    pub fn check(region: &Region, input_grades: Vec<Coeffect>, budget: u32) -> Result<Self, ReceiptError> {
        let output_grades = check_region_coeffects(region, &input_grades, budget).map_err(|e| ReceiptError::Coeffect(Some(e)))?;
        Ok(Self { input_grades, budget, output_grades })
    }

    /// The checker gives exactly this certificate for `region`.
    pub fn holds_for(&self, region: &Region) -> Result<(), ReceiptError> {
        let again = Self::check(region, self.input_grades.clone(), self.budget)?;
        if again == *self { Ok(()) } else { Err(ReceiptError::Coeffect(None)) }
    }
}

/// `outputs = kernel(inputs)` for the region kernel `kernel`, on public inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HypergraphComputeReceipt {
    pub kernel: KernelDigest,
    pub inputs: Vec<Val>,
    pub outputs: Vec<Val>,
    pub coeffect: CoeffectCertificate,
    pub proof: RegionProof,
}

impl HypergraphComputeReceipt {
    /// The digest of what the receipt states (kernel, inputs, outputs), without the proof.
    pub fn statement_digest(&self) -> [u8; 32] {
        digest32(b"dsig.kernel.compute.statement.v1", &[&self.kernel, &vals_bytes(&self.inputs), &vals_bytes(&self.outputs)])
    }
}

/// Run `kernel` on `inputs` and prove the outputs for `context`.
pub fn prove_compute(
    kernel: &RegionKernel,
    inputs: &[Val],
    context: &[u8],
    rng: &mut XofRng,
) -> Result<HypergraphComputeReceipt, ReceiptError> {
    let digest = kernel.digest();
    let coeffect = kernel.coeffect()?;
    let mut t = receipt_transcript(b"dsig.kernel.compute.v1", &digest, context);
    let (circuit, outputs, proof) = prove_region(&kernel.region, &kernel.spec, inputs, &mut t, rng)?;
    if circuit != kernel.circuit {
        return Err(ReceiptError::Kernel);
    }
    Ok(HypergraphComputeReceipt { kernel: digest, inputs: inputs.to_vec(), outputs, coeffect, proof })
}

/// Accept iff `receipt` is for `kernel` and `context`, its outputs are the kernel's on its
/// inputs, and its coeffect certificate is the checker's.
pub fn verify_compute(kernel: &RegionKernel, receipt: &HypergraphComputeReceipt, context: &[u8]) -> Result<(), ReceiptError> {
    let digest = kernel.digest();
    if receipt.kernel != digest {
        return Err(ReceiptError::Kernel);
    }
    if receipt.coeffect.input_grades != kernel.input_grades() || receipt.coeffect.budget != MAX_PROOF_BITS {
        return Err(ReceiptError::Coeffect(None));
    }
    receipt.coeffect.holds_for(&kernel.region)?;
    let mut t = receipt_transcript(b"dsig.kernel.compute.v1", &digest, context);
    verify_region(&kernel.circuit, &receipt.inputs, &receipt.outputs, &receipt.proof, &mut t)?;
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Chain kernels: committed SGD steps
// ---------------------------------------------------------------------------------------------

/// The SGD step and chain link of a hypergraph `f: W (n_params) ++ x -> y` at a learning rate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainKernel {
    pub step: ChainStep,
}

impl ChainKernel {
    /// The kernel of `f`: its training step and chain link come from the pin bundle, or from the
    /// compiler when `(f, n_params, eta)` is not pinned.
    pub fn new(f: &OpenHypergraph, n_params: usize, eta: Fp) -> Result<Self, ReceiptError> {
        chain_step(f, n_params, eta).map(|step| Self { step }).map_err(ReceiptError::Step)
    }

    /// The digest of the link and step hypergraphs, the shape and the learning rate.
    pub fn digest(&self) -> KernelDigest {
        let s = &self.step.step;
        digest32(
            b"dsig.kernel.chain.v1",
            &[
                &self.step.link.canonical_bytes(),
                &s.hg.canonical_bytes(),
                &(s.n_params as u64).to_le_bytes(),
                &(s.n_data as u64).to_le_bytes(),
                &(s.n_out as u64).to_le_bytes(),
                &s.eta.to_bytes(),
            ],
        )
    }
}

/// The digest of a list of public examples.
pub fn examples_digest(examples: &[Example]) -> [u8; 32] {
    let mut parts: Vec<Vec<u8>> = Vec::with_capacity(2 * examples.len());
    for ex in examples {
        parts.push(fps_bytes(&ex.x));
        parts.push(fps_bytes(&ex.target));
    }
    let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
    digest32(b"dsig.kernel.chain.examples.v1", &refs)
}

/// `K = examples.len()` SGD steps of `kernel` from the weights committed in
/// [`Self::weights_before`] to those committed in [`Self::weights_after`], with public losses.
///
/// Each receipt commits its own `W_0`: the commitment scheme is opened once per commitment, so
/// a later receipt cannot start from this one's [`Self::weights_after`] by naming it. A
/// consumer that needs one episode to continue another without revealing the weights between
/// them uses a [`CarriedLearningReceipt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainedLearningReceipt {
    pub kernel: KernelDigest,
    pub examples: Vec<Example>,
    pub proof: ChainProof,
}

impl ChainedLearningReceipt {
    /// `C(W_0)`.
    pub fn weights_before(&self) -> Option<&Commitment> {
        self.proof.commitments.first()
    }

    /// `C(W_K)`.
    pub fn weights_after(&self) -> Option<&Commitment> {
        self.proof.commitments.last()
    }

    pub fn losses(&self) -> &[Fp] {
        &self.proof.losses
    }

    /// The digest of what the receipt states: kernel, examples, losses, the two end commitments
    /// and any revealed end weights.
    pub fn statement_digest(&self) -> [u8; 32] {
        let end = |c: Option<&Commitment>| c.map(Commitment::to_bytes).unwrap_or_default();
        let opt = |w: &Option<Vec<Fp>>| w.as_deref().map_or_else(|| vec![0u8], |w| [&[1u8][..], &fps_bytes(w)].concat());
        digest32(
            b"dsig.kernel.chain.statement.v1",
            &[
                &self.kernel,
                &examples_digest(&self.examples),
                &fps_bytes(&self.proof.losses),
                &end(self.weights_before()),
                &end(self.weights_after()),
                &opt(&self.proof.initial),
                &opt(&self.proof.last),
            ],
        )
    }
}

/// Run `examples.len()` SGD steps of `kernel` from `w0` and prove the chain for `context`.
/// Returns the prover's `W_0, ..., W_K` and the receipt.
pub fn prove_chained_learning(
    kernel: &ChainKernel,
    w0: &[Fp],
    examples: &[Example],
    reveal: Reveal,
    context: &[u8],
    rng: &mut XofRng,
) -> Result<(Vec<Vec<Fp>>, ChainedLearningReceipt), ReceiptError> {
    let digest = kernel.digest();
    let mut t = receipt_transcript(b"dsig.kernel.chain.v1", &digest, context);
    let (weights, proof) = prove_chain(&kernel.step, w0, examples, reveal, &mut t, rng)?;
    Ok((weights, ChainedLearningReceipt { kernel: digest, examples: examples.to_vec(), proof }))
}

/// Accept iff `receipt` is for `kernel` and `context` and its commitments are a chain of SGD
/// steps on its examples with its losses.
pub fn verify_chained_learning(kernel: &ChainKernel, receipt: &ChainedLearningReceipt, context: &[u8]) -> Result<(), ReceiptError> {
    let digest = kernel.digest();
    if receipt.kernel != digest {
        return Err(ReceiptError::Kernel);
    }
    let mut t = receipt_transcript(b"dsig.kernel.chain.v1", &digest, context);
    verify_chain(&kernel.step, &receipt.examples, &receipt.proof, &mut t)?;
    Ok(())
}

/// `K = examples.len()` SGD steps of `kernel` from carried weights to carried weights
/// ([`crate::chained_training::SegmentProof`]): neither end is revealed, and the next receipt
/// starts from this one's end by opening the commitment this one hands on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarriedLearningReceipt {
    pub kernel: KernelDigest,
    pub examples: Vec<Example>,
    pub proof: SegmentProof,
}

impl CarriedLearningReceipt {
    pub fn losses(&self) -> &[Fp] {
        &self.proof.chain.losses
    }
}

/// Run `examples.len()` SGD steps of `kernel` from the carried weights `start` and prove them
/// for `context`. Returns the receipt and the carried end weights.
pub fn prove_carried_learning(
    kernel: &ChainKernel,
    start: CarriedWeights,
    examples: &[Example],
    context: &[u8],
    rng: &mut XofRng,
) -> Result<(CarriedLearningReceipt, CarriedWeights), ReceiptError> {
    let digest = kernel.digest();
    let mut t = receipt_transcript(b"dsig.kernel.chain.carried.v1", &digest, context);
    let (_, proof, end) = prove_chain_segment(&kernel.step, start, examples, &mut t, rng)?;
    Ok((CarriedLearningReceipt { kernel: digest, examples: examples.to_vec(), proof }, end))
}

/// Accept iff `receipt` is for `kernel` and `context`, starts from the weights `start` commits
/// (whose pending claims it discharges) and is a chain of SGD steps on its examples with its
/// losses. Returns the carried end weights, still pending: see
/// [`crate::chained_training::verify_chain_segment`] for what acceptance discharges.
pub fn verify_carried_learning(
    kernel: &ChainKernel,
    start: &SegmentCarry,
    receipt: &CarriedLearningReceipt,
    context: &[u8],
) -> Result<SegmentCarry, ReceiptError> {
    let digest = kernel.digest();
    if receipt.kernel != digest {
        return Err(ReceiptError::Kernel);
    }
    let mut t = receipt_transcript(b"dsig.kernel.chain.carried.v1", &digest, context);
    Ok(verify_chain_segment(&kernel.step, &receipt.examples, start, &receipt.proof, &mut t)?)
}

/// Publish the carried weights `carried` for `context`.
pub fn prove_weights_reveal(kernel: &ChainKernel, carried: CarriedWeights, context: &[u8]) -> Result<CarriedReveal, ReceiptError> {
    let mut t = receipt_transcript(b"dsig.kernel.chain.reveal.v1", &kernel.digest(), context);
    Ok(prove_carried_reveal(&kernel.step, carried, &mut t)?)
}

/// Accept iff `carried` commits `reveal.weights` and its pending claims hold, for `context`.
/// Returns the discharged episodes, the last one included.
pub fn verify_weights_reveal(kernel: &ChainKernel, carried: &SegmentCarry, reveal: &CarriedReveal, context: &[u8]) -> Result<DischargedEpisodeCount, ReceiptError> {
    let mut t = receipt_transcript(b"dsig.kernel.chain.reveal.v1", &kernel.digest(), context);
    Ok(verify_carried_reveal(&kernel.step, carried, reveal, &mut t)?)
}

// ---------------------------------------------------------------------------------------------
// The kernels this crate ships pinned
// ---------------------------------------------------------------------------------------------

/// The kernels of [`crate::dsigc::KERNEL_PINS_CBOR`], written by `dsig-catena`'s `pin_kernels`
/// example. Each is built from the bundle alone.
pub mod pinned {
    use dsig_field::Fp;

    use super::{ChainKernel, ReceiptError, RegionKernel};
    use crate::pancake_catena_weld::{LORA_D_IN, LORA_D_OUT, LORA_PARAMS, ProofSpec, lora_forward};

    /// The pin name of the Catena kernel `stdlib.qwen35.quantized.group-project-delta` (a
    /// quantized group projection feeding one Gated-DeltaNet state update), compiled by upstream
    /// catena-lang and lowered by the Lean compiler.
    pub const CATENA_GROUP_DELTA: &str = "catena/stdlib.qwen35.quantized.group-project-delta";
    /// Its inputs are 18 words of at most this many bits.
    pub const CATENA_GROUP_DELTA_INPUT_BITS: u32 = 10;
    pub const CATENA_GROUP_DELTA_INPUTS: usize = 18;

    /// [`CATENA_GROUP_DELTA`] at [`CATENA_GROUP_DELTA_INPUT_BITS`].
    pub fn catena_group_delta() -> Result<RegionKernel, ReceiptError> {
        RegionKernel::pinned(
            CATENA_GROUP_DELTA,
            ProofSpec { input_bits: vec![CATENA_GROUP_DELTA_INPUT_BITS; CATENA_GROUP_DELTA_INPUTS] },
        )
    }

    /// The frozen base weights `W0` (`LORA_D_OUT x LORA_D_IN`, row-major) of [`lora_memory`].
    pub const LORA_MEMORY_W0: [u64; LORA_D_OUT * LORA_D_IN] = [3, 1, 4, 1, 5, 9, 2, 6];
    /// `1 / LORA_MEMORY_INV_ETA` is the learning rate of [`lora_memory`].
    pub const LORA_MEMORY_INV_ETA: u64 = 16;

    /// The chain kernel of the LoRA adapter `(A, B, x) -> W0 x + B (A x)` over the frozen
    /// [`LORA_MEMORY_W0`]: its `LORA_PARAMS` trainable words are the fast weights `A ++ B`, one
    /// SGD step is one consolidation of an example `(x, target)` into them.
    pub fn lora_memory() -> Result<ChainKernel, ReceiptError> {
        let f = lora_forward(&LORA_MEMORY_W0.map(Fp::new)).map_err(|e| ReceiptError::Region(e.into()))?;
        ChainKernel::new(&f, LORA_PARAMS, Fp::new(LORA_MEMORY_INV_ETA).inverse())
    }
}

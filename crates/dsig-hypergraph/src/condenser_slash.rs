//! Optimistic committed condenser steps with succinct, tiered zero-knowledge fraud challenges.
//!
//! The happy path evaluates the actual `Op::Lookup` table, commits the input and output shares in
//! hiding WHIR tables, and emits a 32-byte receipt. No sumcheck or opening is run unless the step
//! is challenged. The challenge circuit lowers the same lookup to boolean one-hot selectors,
//! an exact address equation and a table inner product, then proves all transition residuals zero
//! with the Libra-masked adjoint prover. `C_in`, `C_out`, the private peeling/selector witness and
//! the masks are each opened exactly once. The private activation and output shares are never
//! public inputs or public outputs of the proof.

use dsig_field::fp::P;
use dsig_field::keccak::{DOMAIN_CONDENSER_RECEIPT, turboshake256};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_whir::{Commitment, ProverState, SecurityTier, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::open_hypergraph::loader::{LoadError, condenser_step_of};
use crate::open_hypergraph::{HgError, OpenHypergraph};
use crate::optic_adjoint::{
    AdjointError, ZkAdjointProof, ZkLayout, ZkShape, hiding_params_for_tier, hiding_table,
    prove_zk_from_trace, verify_optic_adjoint_zk, zk_aux_table, zk_shape,
};
use crate::optic_shout::{OneHotLookup, OpticShoutError};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CondenserFunction {
    SiLU,
    RMSNorm,
}

/// Public fixed-point relation. `q = rescale * peeled + bias` must be a canonical six-bit address.
/// SiLU outputs `table[q]`; RMSNorm uses `q` for the mean square and outputs
/// `output_scale * peeled * table[q]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CondenserSpec {
    pub width: usize,
    pub function: CondenserFunction,
    pub table: [Fp; 64],
    pub rescale: Fp,
    pub bias: Fp,
    pub output_scale: Fp,
}

fn fp_of_i64(x: i64) -> Fp {
    if x >= 0 { Fp::new(x as u64) } else { Fp::new(P - x.unsigned_abs()) }
}

fn fixed_unit(fraction_bits: u32) -> Result<u64, CondenserError> {
    if fraction_bits > 20 {
        return Err(CondenserError::Shape);
    }
    Ok(1u64 << fraction_bits)
}

/// Fixed-iteration series on `[-8, 0]`, using only IEEE basic arithmetic rather than a platform
/// math library. Forty-eight terms are ample for the public SiLU quantization grid.
fn exp_negative(x: f64) -> f64 {
    debug_assert!((-8.0..=0.0).contains(&x));
    let mut sum = 1.0;
    let mut term = 1.0;
    for k in 1..=48 {
        term = term * x / k as f64;
        sum += term;
    }
    sum
}

/// Fixed-iteration Newton square root for the public RMSNorm gain table.
fn sqrt_newton(x: f64) -> f64 {
    let mut guess = (x + 1.0) * 0.5;
    for _ in 0..32 {
        guess = (guess + x / guess) * 0.5;
    }
    guess
}

impl CondenserSpec {
    /// Six-bit signed SiLU domain `[-8, 7.75]`, quantized to `fraction_bits` output bits.
    pub fn silu(width: usize, fraction_bits: u32) -> Result<Self, CondenserError> {
        let unit = fixed_unit(fraction_bits)?;
        let table = core::array::from_fn(|i| {
            let x = (i as f64 - 32.0) / 4.0;
            let sigmoid = if x >= 0.0 {
                1.0 / (1.0 + exp_negative(-x))
            } else {
                let exponential = exp_negative(x);
                exponential / (1.0 + exponential)
            };
            let y = x * sigmoid;
            fp_of_i64((y * unit as f64).round() as i64)
        });
        Ok(Self {
            width,
            function: CondenserFunction::SiLU,
            table,
            rescale: Fp::new(4) * Fp::new(unit).inverse(),
            bias: Fp::new(32),
            output_scale: Fp::ONE,
        })
    }

    /// RMSNorm gain table indexed by quantized mean square, with a fixed `2^-20` epsilon.
    pub fn rms_norm(width: usize, fraction_bits: u32) -> Result<Self, CondenserError> {
        let unit = fixed_unit(fraction_bits)?;
        let table = core::array::from_fn(|i| {
            let mean_square = i as f64 + 1.0 / 1_048_576.0;
            let gain = 1.0 / sqrt_newton(mean_square);
            fp_of_i64((gain * unit as f64).round() as i64)
        });
        Ok(Self {
            width,
            function: CondenserFunction::RMSNorm,
            table,
            rescale: Fp::new(unit * unit).inverse(),
            bias: Fp::ZERO,
            output_scale: Fp::new(unit).inverse(),
        })
    }

    fn selector_len(&self) -> usize {
        match self.function {
            CondenserFunction::SiLU => 64 * self.width,
            CondenserFunction::RMSNorm => 64,
        }
    }
}

/// The signed happy-path object is exactly 32 bytes. The signature itself is supplied by the
/// deployed post-quantum signer through [`CondenserStepStatement::sign`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CondenserStepReceipt(pub [u8; 32]);

impl CondenserStepReceipt {
    pub const BYTES: usize = 32;

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CondenserStepStatement {
    pub receipt: CondenserStepReceipt,
    pub input_commitment: Commitment,
    pub output_commitment: Commitment,
    pub step_seq: u64,
}

pub struct SignedCondenserStepReceipt<S> {
    pub statement: CondenserStepStatement,
    pub signature: S,
}

impl CondenserStepStatement {
    pub fn sign<S>(self, signer: impl FnOnce(&[u8; 32]) -> S) -> SignedCondenserStepReceipt<S> {
        let signature = signer(self.receipt.as_bytes());
        SignedCondenserStepReceipt { statement: self, signature }
    }
}

impl<S> SignedCondenserStepReceipt<S> {
    pub fn verify_signature(&self, verifier: impl FnOnce(&[u8; 32], &S) -> bool) -> bool {
        verifier(self.statement.receipt.as_bytes(), &self.signature)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CondenserError {
    Shape,
    Receipt,
    Graph(HgError),
    Load(LoadError),
    Lookup(OpticShoutError),
    Adjoint(AdjointError),
    Whir(WhirError),
}

impl From<HgError> for CondenserError {
    fn from(value: HgError) -> Self {
        Self::Graph(value)
    }
}

impl From<LoadError> for CondenserError {
    fn from(value: LoadError) -> Self {
        Self::Load(value)
    }
}

impl From<OpticShoutError> for CondenserError {
    fn from(value: OpticShoutError) -> Self {
        Self::Lookup(value)
    }
}

impl From<AdjointError> for CondenserError {
    fn from(value: AdjointError) -> Self {
        Self::Adjoint(value)
    }
}

impl From<WhirError> for CondenserError {
    fn from(value: WhirError) -> Self {
        Self::Whir(value)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conviction {
    InvalidCondenserTransition,
}

#[derive(Clone, Debug)]
struct CondenserCircuit {
    graph: OpenHypergraph,
    lookup: OneHotLookup,
    layout: ZkLayout,
    shape: ZkShape,
}

impl CondenserCircuit {
    fn new(spec: &CondenserSpec) -> Result<Self, CondenserError> {
        if spec.width == 0 || spec.width > u32::MAX as usize || spec.rescale == Fp::ZERO || spec.output_scale == Fp::ZERO {
            return Err(CondenserError::Shape);
        }
        let kind = match spec.function { CondenserFunction::SiLU => 0, CondenserFunction::RMSNorm => 1 };
        let graph = condenser_step_of(kind, spec.width, &spec.table, spec.rescale, spec.bias, spec.output_scale)?;
        graph.stratify_parallel_layers()?;
        let lookup = OneHotLookup::new(spec.table);
        let layout = ZkLayout {
            segments: vec![(spec.width, true), (spec.width, true), (spec.width + spec.selector_len(), true)],
        };
        let shape = zk_shape(&graph, &layout)?;
        Ok(Self { graph, lookup, layout, shape })
    }
}

#[derive(Clone, Debug)]
pub struct CondenserProver {
    spec: CondenserSpec,
    tier: SecurityTier,
    circuit: CondenserCircuit,
}

impl CondenserProver {
    pub fn new(spec: CondenserSpec, tier: SecurityTier) -> Result<Self, CondenserError> {
        let circuit = CondenserCircuit::new(&spec)?;
        Ok(Self { spec, tier, circuit })
    }

    pub fn everyday80(spec: CondenserSpec) -> Result<Self, CondenserError> {
        Self::new(spec, SecurityTier::Everyday80)
    }

    pub fn tier(&self) -> SecurityTier {
        self.tier
    }

    pub fn spec(&self) -> &CondenserSpec {
        &self.spec
    }

    pub fn statement(&self, step_seq: u64, input_commitment: Commitment, output_commitment: Commitment) -> CondenserStepStatement {
        let graph = self.circuit.graph.canonical_bytes();
        let input = input_commitment.to_bytes();
        let output = output_commitment.to_bytes();
        let seq = step_seq.to_le_bytes();
        let tier = [match self.tier { SecurityTier::Everyday80 => 0, SecurityTier::Standard128 => 1 }];
        let parts: Vec<&[u8]> = vec![b"condenser-step/v1", &graph, &tier, &seq, &input, &output];
        let mut bytes = Vec::new();
        for part in parts {
            bytes.extend_from_slice(&(part.len() as u64).to_le_bytes());
            bytes.extend_from_slice(part);
        }
        let mut receipt = [0u8; 32];
        turboshake256(&bytes, DOMAIN_CONDENSER_RECEIPT, &mut receipt);
        CondenserStepStatement {
            receipt: CondenserStepReceipt(receipt),
            input_commitment,
            output_commitment,
            step_seq,
        }
    }

    fn params(&self, len: usize) -> WhirParams {
        hiding_params_for_tier(len, self.tier)
    }

    fn evaluate(&self, input_share: &[Fp], droplets: &[Fp]) -> Result<Evaluation, CondenserError> {
        if input_share.len() != self.spec.width || droplets.len() != self.spec.width {
            return Err(CondenserError::Shape);
        }
        let peeled: Vec<Fp> = input_share.iter().zip(droplets).map(|(&x, &d)| x - d).collect();
        let mut selectors = Vec::with_capacity(self.spec.selector_len());
        let mut output = Vec::with_capacity(self.spec.width);
        match self.spec.function {
            CondenserFunction::SiLU => {
                for x in peeled {
                    let address = self.spec.rescale * x + self.spec.bias;
                    let (_, value, one_hot) = self.circuit.lookup.eval(address)?;
                    selectors.extend_from_slice(&one_hot);
                    output.push(value);
                }
            }
            CondenserFunction::RMSNorm => {
                let sum = peeled.iter().map(|x| *x * *x).sum::<Fp>();
                let mean = sum * Fp::new(self.spec.width as u64).inverse();
                let address = self.spec.rescale * mean + self.spec.bias;
                let (_, gain, one_hot) = self.circuit.lookup.eval(address)?;
                selectors.extend_from_slice(&one_hot);
                output.extend(peeled.iter().map(|x| self.spec.output_scale * *x * gain));
            }
        }
        Ok(Evaluation { output, selectors })
    }

    /// Happy path: two hiding commitments and a receipt, with no zero-knowledge proof.
    pub fn execute_step(
        &self,
        input_share: &[Fp],
        droplets: &[Fp],
        step_seq: u64,
        rng: &mut XofRng,
    ) -> Result<CondenserStep, CondenserError> {
        let evaluation = self.evaluate(input_share, droplets)?;
        let (input_commitment, input_table, input_state) = commit_values(input_share, &self.params(input_share.len()), rng);
        let (output_commitment, output_table, output_state) = commit_values(&evaluation.output, &self.params(evaluation.output.len()), rng);
        let statement = self.statement(step_seq, input_commitment, output_commitment);
        Ok(CondenserStep {
            statement,
            witness: CondenserStepWitness {
                input_share: input_share.to_vec(),
                output_share: evaluation.output,
                droplets: droplets.to_vec(),
                selectors: evaluation.selectors,
                input_table,
                output_table,
                input_state: Some(input_state),
                output_state: Some(output_state),
            },
        })
    }
}

struct Evaluation {
    output: Vec<Fp>,
    selectors: Vec<Fp>,
}

fn commit_values(values: &[Fp], params: &WhirParams, rng: &mut XofRng) -> (Commitment, Vec<Fp>, ProverState) {
    let table = hiding_table(values, rng);
    let (commitment, state) = commit(params, &table, rng);
    (commitment, table, state)
}

struct CondenserStepWitness {
    input_share: Vec<Fp>,
    output_share: Vec<Fp>,
    droplets: Vec<Fp>,
    selectors: Vec<Fp>,
    input_table: Vec<Fp>,
    output_table: Vec<Fp>,
    input_state: Option<ProverState>,
    output_state: Option<ProverState>,
}

/// A live optimistic step. The statement is public; the witness and unopened states stay with the
/// condenser until a VRF audit or identifiable abort challenges this exact receipt.
pub struct CondenserStep {
    pub statement: CondenserStepStatement,
    witness: CondenserStepWitness,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CondenserStepProof {
    pub statement: CondenserStepStatement,
    pub witness_commitment: Commitment,
    pub aux_commitment: Commitment,
    pub transition: ZkAdjointProof,
    pub input_opening: WhirProof,
    pub output_opening: WhirProof,
    pub witness_opening: WhirProof,
    pub aux_opening: WhirProof,
}

impl CondenserStepProof {
    pub fn size_bytes(&self) -> usize {
        32 + 8
            + self.statement.input_commitment.to_bytes().len()
            + self.statement.output_commitment.to_bytes().len()
            + self.witness_commitment.to_bytes().len()
            + self.aux_commitment.to_bytes().len()
            + self.transition.size_bytes()
            + self.input_opening.to_bytes().len()
            + self.output_opening.to_bytes().len()
            + self.witness_opening.to_bytes().len()
            + self.aux_opening.to_bytes().len()
    }
}

fn bind_challenge(statement: &CondenserStepStatement, tier: SecurityTier, t: &mut Transcript) {
    t.absorb(b"condenser-challenge/receipt", statement.receipt.as_bytes());
    t.absorb(b"condenser-challenge/tier", tier.name().as_bytes());
    t.absorb(b"condenser-challenge/seq", &statement.step_seq.to_le_bytes());
}

/// Prove a challenged step, including a dishonest claimed output (whose proof verification will
/// fail). The statement receipt is rechecked before any prover work.
pub fn prove_condenser_step(
    prover: &CondenserProver,
    mut step: CondenserStep,
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<CondenserStepProof, CondenserError> {
    let expected = prover.statement(step.statement.step_seq, step.statement.input_commitment, step.statement.output_commitment);
    if expected.receipt != step.statement.receipt
        || step.witness.input_share.len() != prover.spec.width
        || step.witness.output_share.len() != prover.spec.width
        || step.witness.droplets.len() != prover.spec.width
        || step.witness.selectors.len() != prover.spec.selector_len()
    {
        return Err(CondenserError::Receipt);
    }
    let private_values = [&step.witness.droplets[..], &step.witness.selectors[..]].concat();
    let all_inputs = [
        &step.witness.input_share[..],
        &step.witness.output_share[..],
        &private_values,
    ]
    .concat();
    let wires = prover.circuit.graph.eval_wires(&all_inputs)?;
    let zero_outputs = vec![Fp::ZERO; prover.circuit.graph.outputs().len()];
    let witness_params = prover.params(private_values.len());
    let (witness_commitment, witness_table, witness_state) = commit_values(&private_values, &witness_params, rng);
    let aux_table = zk_aux_table(&prover.circuit.shape, rng);
    let aux_params = prover.params(prover.circuit.shape.aux_len());
    let (aux_commitment, aux_state) = commit(&aux_params, &aux_table, rng);
    let commitments = [
        step.statement.input_commitment,
        step.statement.output_commitment,
        witness_commitment,
        aux_commitment,
    ];
    bind_challenge(&step.statement, prover.tier, t);
    let tables = [
        &step.witness.input_table[..],
        &step.witness.output_table[..],
        &witness_table[..],
        &aux_table[..],
    ];
    let (transition, claims) = prove_zk_from_trace(
        &prover.circuit.graph,
        &prover.circuit.layout,
        &prover.circuit.shape,
        &wires,
        &zero_outputs,
        &tables,
        &commitments,
        t,
    )?;
    let input_state = step.witness.input_state.take().ok_or(CondenserError::Shape)?;
    let output_state = step.witness.output_state.take().ok_or(CondenserError::Shape)?;
    let input_opening = open(&prover.params(step.witness.input_share.len()), input_state, &claims.tables[0], t)?;
    let output_opening = open(&prover.params(step.witness.output_share.len()), output_state, &claims.tables[1], t)?;
    let witness_opening = open(&witness_params, witness_state, &claims.tables[2], t)?;
    let aux_opening = open(&aux_params, aux_state, &claims.tables[3], t)?;
    Ok(CondenserStepProof {
        statement: step.statement,
        witness_commitment,
        aux_commitment,
        transition,
        input_opening,
        output_opening,
        witness_opening,
        aux_opening,
    })
}

/// Verify a fraud challenge. Every malformed statement, invalid residual, substituted commitment
/// or bad opening is the same attributable conviction.
pub fn verify_condenser_step(
    prover: &CondenserProver,
    proof: &CondenserStepProof,
    t: &mut Transcript,
) -> Result<(), Conviction> {
    (|| -> Result<(), CondenserError> {
        let expected = prover.statement(proof.statement.step_seq, proof.statement.input_commitment, proof.statement.output_commitment);
        if expected.receipt != proof.statement.receipt {
            return Err(CondenserError::Receipt);
        }
        let private_len = prover.spec.width + prover.spec.selector_len();
        let commitments = [
            proof.statement.input_commitment,
            proof.statement.output_commitment,
            proof.witness_commitment,
            proof.aux_commitment,
        ];
        let zero_outputs = vec![Fp::ZERO; prover.circuit.graph.outputs().len()];
        bind_challenge(&proof.statement, prover.tier, t);
        let claims = verify_optic_adjoint_zk(
            &prover.circuit.graph,
            &prover.circuit.layout,
            &prover.circuit.shape,
            &[],
            &zero_outputs,
            &commitments,
            &proof.transition,
            t,
        )?;
        verify(&prover.params(prover.spec.width), &commitments[0], &claims.tables[0], &proof.input_opening, t)?;
        verify(&prover.params(prover.spec.width), &commitments[1], &claims.tables[1], &proof.output_opening, t)?;
        verify(&prover.params(private_len), &commitments[2], &claims.tables[2], &proof.witness_opening, t)?;
        verify(
            &prover.params(prover.circuit.shape.aux_len()),
            &commitments[3],
            &claims.tables[3],
            &proof.aux_opening,
            t,
        )?;
        Ok(())
    })()
    .map_err(|_| Conviction::InvalidCondenserTransition)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn transcript() -> Transcript {
        Transcript::new(b"condenser-slash-tests")
    }

    fn honest_step(spec: CondenserSpec, tier: SecurityTier, seed: u8) -> (CondenserProver, CondenserStep) {
        let prover = CondenserProver::new(spec.clone(), tier).unwrap();
        let input: Vec<Fp> = (0..spec.width).map(|i| Fp::new((4 + i) as u64)).collect();
        let droplets: Vec<Fp> = (0..spec.width).map(|i| Fp::new(i as u64)).collect();
        let step = prover.execute_step(&input, &droplets, 41, &mut XofRng::from_seed([seed; 32])).unwrap();
        (prover, step)
    }

    #[test]
    fn quantized_tables_have_reference_entries() {
        let silu = CondenserSpec::silu(1, 2).unwrap();
        assert_eq!(silu.table[32], Fp::ZERO);
        assert_eq!(silu.table[36], Fp::new(3));
        assert_eq!(silu.table[28], fp_of_i64(-1));
        let rms = CondenserSpec::rms_norm(1, 2).unwrap();
        assert_eq!(rms.table[0], Fp::new(4096));
        assert_eq!(rms.table[1], Fp::new(4));
    }

    #[test]
    fn honest_silu_challenges_verify_at_both_tiers() {
        for (tier, seed) in [(SecurityTier::Everyday80, 21), (SecurityTier::Standard128, 22)] {
            let spec = CondenserSpec::silu(2, 2).unwrap();
            let (prover, step) = honest_step(spec, tier, seed);
            assert_eq!(step.statement.receipt.as_bytes().len(), 32);
            let signed = step.statement.sign(|receipt| receipt.to_vec());
            assert!(signed.verify_signature(|receipt, signature| receipt.as_slice() == signature.as_slice()));
            let proof = prove_condenser_step(&prover, step, &mut transcript(), &mut XofRng::from_seed([seed + 1; 32])).unwrap();
            verify_condenser_step(&prover, &proof, &mut transcript()).unwrap();
            eprintln!("{} SiLU fraud proof: {} bytes", tier.name(), proof.size_bytes());
        }
    }

    #[test]
    fn honest_rms_norm_challenge_verifies() {
        let spec = CondenserSpec::rms_norm(2, 2).unwrap();
        let (prover, step) = honest_step(spec, SecurityTier::Everyday80, 31);
        let proof = prove_condenser_step(&prover, step, &mut transcript(), &mut XofRng::from_seed([32; 32])).unwrap();
        verify_condenser_step(&prover, &proof, &mut transcript()).unwrap();
    }

    #[test]
    fn one_entry_output_lie_is_convicted() {
        for (spec, seed) in [
            (CondenserSpec::silu(2, 2).unwrap(), 41u8),
            (CondenserSpec::rms_norm(2, 2).unwrap(), 61u8),
        ] {
            let (prover, mut step) = honest_step(spec, SecurityTier::Everyday80, seed);
            step.witness.output_share[1] += Fp::ONE;
            let (commitment, table, state) = commit_values(
                &step.witness.output_share,
                &prover.params(step.witness.output_share.len()),
                &mut XofRng::from_seed([seed + 1; 32]),
            );
            step.witness.output_table = table;
            step.witness.output_state = Some(state);
            step.statement = prover.statement(step.statement.step_seq, step.statement.input_commitment, commitment);
            let proof = prove_condenser_step(&prover, step, &mut transcript(), &mut XofRng::from_seed([seed + 2; 32])).unwrap();
            assert_eq!(verify_condenser_step(&prover, &proof, &mut transcript()), Err(Conviction::InvalidCondenserTransition));
        }
    }

    #[test]
    fn substituted_receipt_is_convicted_before_openings() {
        let spec = CondenserSpec::silu(1, 2).unwrap();
        let (prover, step) = honest_step(spec, SecurityTier::Everyday80, 51);
        let mut proof = prove_condenser_step(&prover, step, &mut transcript(), &mut XofRng::from_seed([52; 32])).unwrap();
        proof.statement.receipt.0[0] ^= 1;
        assert_eq!(verify_condenser_step(&prover, &proof, &mut transcript()), Err(Conviction::InvalidCondenserTransition));
    }
}

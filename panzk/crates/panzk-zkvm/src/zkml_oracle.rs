//! Verifiable `zkML` tool-call caveats: a third-party caveat whose discharge counts only
//! together with a verified `Ternary Bonsai` (`prism_hadamard_qwen35`) self-adjoint Hadamard +
//! `g128` ternary `Optic` + `WHIR` proof ([`dsig_hypergraph::ternary_bonsai::verify_bonsai_public_optic`]),
//! optionally chained into an `Optic + Shout` nonlinear lookup activation step
//! ([`dsig_hypergraph::optic_shout::verify_optic_with_shout`]) and bound to a zero-knowledge
//! `umem` Twist continuation boundary ([`dsig_twist::UmemBoundary`]).
//!
//! Mirrors [`crate::zktls_oracle`]:
//!
//! * The caveat's verifier registers the public model layer terms once ([`ZkMlBonsaiCaveat`]):
//!   exact `TernaryGroupMatrix::transcript_digest()` (binding every single trit, `g128` scale,
//!   and Hadamard sign), layer shape `(rows, cols, hadamard_block)`, optional pinned WHIR input
//!   commitment, optional pinned output digest, optional nonlinear `Optic + Shout` lookup graph
//!   digest + deterministic quantization binding, and optional suspended [`UmemBoundary`].
//! * A discharge of `(verifier, caveat_id)` carries a [`VerifiedBonsaiLayerReceipt`]; the
//!   verifier's tag must cover [`zkml_discharge_message`] (binding both the [`DischargeToken`]
//!   and the receipt's [`VerifiedBonsaiLayerReceipt::receipt_commitment`]).
//! * [`verify_zkml_discharge`] checks the tag first, verifies that the public `TernaryGroupMatrix`
//!   matches `model_layer_digest`, runs `verify_bonsai_public_optic` (`0` butterfly muls, `0`
//!   trit muls, `0` committed butterfly wires), and (when configured) checks deterministic
//!   quantization from `y` and runs `verify_optic_with_shout` on the nonlinear activation step.

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::optic_shout::{
    OpticShoutError, OpticShoutProof, prove_optic_with_shout, verify_optic_with_shout,
};
use dsig_hypergraph::ternary_bonsai::{
    BonsaiPublicOpticProof, BonsaiVerifyError, HadamardBonsaiStats, TernaryGroupMatrix,
    prove_bonsai_public_optic, verify_bonsai_public_optic,
};
use dsig_hypergraph::{Op, OpenHypergraph};
use dsig_twist::UmemBoundary;

use crate::bushel_host::{Digest50, DischargeToken, PrincipalId, digest50, discharge_message};

/// Deterministic projection mapping verified linear Bonsai layer outputs `y[0..count]` to public
/// lookup-table inputs fed into the optional `Optic + Shout` nonlinear activation hypergraph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NonlinearQuantize {
    /// Pass `y[0..count]` verbatim as lookup addresses.
    Exact { count: usize },
    /// Mask the low `bits` (`1..=16`) of each `y[i].value()` into `0..(1 << bits)`.
    LowBits { count: usize, bits: u8 },
}

impl NonlinearQuantize {
    #[inline]
    pub const fn count(self) -> usize {
        match self {
            Self::Exact { count } | Self::LowBits { count, .. } => count,
        }
    }

    pub fn project(self, y: &[Fp]) -> Result<Vec<Fp>, ZkMlOracleError> {
        let count = self.count();
        if count == 0 || y.len() < count {
            return Err(ZkMlOracleError::NonlinearInputMismatch);
        }
        match self {
            Self::Exact { count } => Ok(y[..count].to_vec()),
            Self::LowBits { count, bits } => {
                if !(1..=16).contains(&bits) {
                    return Err(ZkMlOracleError::NonlinearInputMismatch);
                }
                let mask = (1u64 << bits) - 1;
                Ok(y[..count].iter().map(|v| Fp::new(v.value() & mask)).collect())
            }
        }
    }

    fn to_bytes(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(10);
        match self {
            Self::Exact { count } => {
                out.push(0);
                out.extend_from_slice(&(count as u64).to_le_bytes());
            }
            Self::LowBits { count, bits } => {
                out.push(1);
                out.extend_from_slice(&(count as u64).to_le_bytes());
                out.push(bits);
            }
        }
        out
    }
}

/// Canonical 50-byte digest of a nonlinear `OpenHypergraph` (binding every op, wire, and LUT entry).
pub fn nonlinear_graph_digest(graph: &OpenHypergraph) -> Digest50 {
    digest50(b"bushel.zkml.bonsai.nonlinear_graph.v1", &[&graph.canonical_bytes()])
}

/// Canonical 50-byte digest of a vector of `Fp` outputs (`y` or post-nonlinear activations).
pub fn fp_vector_digest(values: &[Fp]) -> Digest50 {
    let mut bytes = Vec::with_capacity(8 + 8 * values.len());
    bytes.extend_from_slice(&(values.len() as u64).to_le_bytes());
    for v in values {
        bytes.extend_from_slice(&v.value().to_le_bytes());
    }
    digest50(b"bushel.zkml.bonsai.fp_vec.v1", &[&bytes])
}

/// Build a parallel `count`-lane `Op::Lookup` nonlinear activation hypergraph over a power-of-two
/// public lookup table `table` (e.g. quantized ReLU / SiLU / GELU), ready for `Optic + Shout`.
pub fn build_lookup_activation_graph(table: &[Fp], count: usize) -> Option<OpenHypergraph> {
    if count == 0 || table.len() < 2 || !table.len().is_power_of_two() || table.len() > u32::MAX as usize {
        return None;
    }
    let single = OpenHypergraph::singleton(Op::Lookup { len: table.len() as u32, at: 0 }, table);
    let mut acc = single.clone();
    for _ in 1..count {
        acc = acc.tensor(&single);
    }
    Some(acc)
}

/// The public terms of a `zkML` Bonsai tool-call caveat `(verifier, caveat_id)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkMlBonsaiCaveat {
    /// The caveat verifier that registers these terms and tags discharges.
    pub verifier: PrincipalId,
    pub caveat_id: u64,
    /// Exact [`TernaryGroupMatrix::transcript_digest`] binding every weight trit, `g128` scale,
    /// Hadamard sign, and matrix dimension.
    pub model_layer_digest: [u8; 32],
    pub rows: u32,
    pub cols: u32,
    pub hadamard_block: u32,
    /// Optional pinned WHIR commitment root of the input activation vector `x`.
    pub expected_input_commitment: Option<Digest50>,
    /// Optional pinned [`fp_vector_digest`] of the final layer outputs (nonlinear outputs when
    /// `nonlinear` is `Some`, otherwise the linear layer output `y`).
    pub expected_output_digest: Option<Digest50>,
    /// Optional `Optic + Shout` nonlinear lookup activation step pinned by `(graph_digest, quantize)`.
    pub nonlinear: Option<(Digest50, NonlinearQuantize)>,
    /// Optional suspended `umem` Twist continuation boundary bound to this inference query.
    pub required_umem_boundary: Option<UmemBoundary>,
}

impl ZkMlBonsaiCaveat {
    /// Canonical 50-byte digest signed by `verifier` when registering this caveat on `BushelHost`.
    pub fn digest(&self) -> Digest50 {
        let in_flag = [u8::from(self.expected_input_commitment.is_some())];
        let in_comm = self.expected_input_commitment.unwrap_or([0u8; 50]);
        let out_flag = [u8::from(self.expected_output_digest.is_some())];
        let out_dig = self.expected_output_digest.unwrap_or([0u8; 50]);
        let (nl_flag, nl_dig, nl_q) = match self.nonlinear {
            Some((d, q)) => ([1u8], d, q.to_bytes()),
            None => ([0u8], [0u8; 50], Vec::new()),
        };
        let (ub_flag, ub_bytes) = match self.required_umem_boundary {
            Some(b) => ([1u8], b.to_bytes()),
            None => ([0u8], Vec::new()),
        };
        digest50(
            b"bushel.authmesh.zkml_bonsai_caveat.v1",
            &[
                &self.verifier.to_le_bytes(),
                &self.caveat_id.to_le_bytes(),
                &self.model_layer_digest,
                &self.rows.to_le_bytes(),
                &self.cols.to_le_bytes(),
                &self.hadamard_block.to_le_bytes(),
                &in_flag,
                &in_comm,
                &out_flag,
                &out_dig,
                &nl_flag,
                &nl_dig,
                &nl_q,
                &ub_flag,
                &ub_bytes,
            ],
        )
    }

    /// Check that `layer` and optional `nonlinear_graph` match the pinned public specification.
    pub fn validate_spec(
        &self,
        layer: &TernaryGroupMatrix,
        nonlinear_graph: Option<&OpenHypergraph>,
    ) -> Result<(), ZkMlOracleError> {
        layer.validate_masks().map_err(ZkMlOracleError::Bonsai)?;
        let block = self.hadamard_block as usize;
        if layer.rows != self.rows as usize
            || layer.cols != self.cols as usize
            || block == 0
            || !block.is_power_of_two()
            || !layer.cols.is_multiple_of(block)
        {
            return Err(ZkMlOracleError::Shape);
        }
        if layer.transcript_digest() != self.model_layer_digest {
            return Err(ZkMlOracleError::LayerDigestMismatch);
        }
        match (self.nonlinear, nonlinear_graph) {
            (None, None) => Ok(()),
            (Some((expected_digest, quantize)), Some(graph)) => {
                if nonlinear_graph_digest(graph) != expected_digest {
                    return Err(ZkMlOracleError::NonlinearGraphMismatch);
                }
                if graph.inputs().len() != quantize.count() || quantize.count() > layer.rows {
                    return Err(ZkMlOracleError::Shape);
                }
                Ok(())
            }
            _ => Err(ZkMlOracleError::NonlinearGraphMismatch),
        }
    }
}

/// Registered `zkML` caveat together with its public model layer and optional nonlinear lookup graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredZkMlBonsaiCaveat {
    pub caveat: ZkMlBonsaiCaveat,
    pub layer: TernaryGroupMatrix,
    pub nonlinear_graph: Option<OpenHypergraph>,
}

/// Optional `Optic + Shout` nonlinear activation lookup proof attached to a Bonsai layer receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BonsaiNonlinearStep {
    /// Deterministic lookup inputs projected from the verified linear layer output `y`.
    pub lookup_inputs: Vec<Fp>,
    /// Nonlinear activation outputs proved against the pinned `Op::Lookup` hypergraph.
    pub nonlinear_outputs: Vec<Fp>,
    /// Composed `Optic + Shout` proof over the pinned nonlinear hypergraph.
    pub proof: OpticShoutProof,
}

/// Verifiable `zkML` Bonsai inference receipt discharging a [`ZkMlBonsaiCaveat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedBonsaiLayerReceipt {
    /// Public linear projection output `y = Scale_{g128}(W_tern * R_block(x))`.
    pub y: Vec<Fp>,
    /// Self-adjoint Hadamard + `g128` ternary `Optic` + `WHIR` proof (`0` butterfly muls/wires).
    pub optic_proof: BonsaiPublicOpticProof,
    /// Optional composed `Optic + Shout` nonlinear lookup activation proof over `y`.
    pub nonlinear: Option<BonsaiNonlinearStep>,
    /// Optional suspended `umem` Twist boundary bound into this inference tool call.
    pub umem_boundary: Option<UmemBoundary>,
}

impl VerifiedBonsaiLayerReceipt {
    /// The final public output vector produced by this receipt (nonlinear outputs if present,
    /// otherwise linear projection `y`).
    pub fn effective_outputs(&self) -> &[Fp] {
        match &self.nonlinear {
            Some(step) => &step.nonlinear_outputs,
            None => &self.y,
        }
    }

    /// Canonical 50-byte commitment over the receipt's input commitment, outputs, optional
    /// nonlinear step commitments, and optional `umem` boundary.
    pub fn receipt_commitment(&self) -> Digest50 {
        let y_dig = fp_vector_digest(&self.y);
        let (nl_flag, nl_in, nl_out, nl_comm) = match &self.nonlinear {
            Some(step) => (
                [1u8],
                fp_vector_digest(&step.lookup_inputs),
                fp_vector_digest(&step.nonlinear_outputs),
                step.proof.cut_commitment.root,
            ),
            None => ([0u8], [0u8; 50], [0u8; 50], [0u8; 50]),
        };
        let (ub_flag, ub_bytes) = match self.umem_boundary {
            Some(b) => ([1u8], b.to_bytes()),
            None => ([0u8], Vec::new()),
        };
        digest50(
            b"bushel.zkml.bonsai.receipt_commit.v1",
            &[
                &self.optic_proof.x_commitment.root,
                &y_dig,
                &nl_flag,
                &nl_in,
                &nl_out,
                &nl_comm,
                &ub_flag,
                &ub_bytes,
            ],
        )
    }
}

/// The message a caveat verifier tags to discharge a [`ZkMlBonsaiCaveat`]: binds both the
/// [`DischargeToken`] and the verified receipt's [`VerifiedBonsaiLayerReceipt::receipt_commitment`].
/// A plain tag over [`discharge_message`] alone never discharges a `zkML` caveat.
pub fn zkml_discharge_message(token: &DischargeToken, receipt_commitment: &Digest50) -> Digest50 {
    digest50(
        b"bushel.authmesh.discharge.zkml_bonsai.v1",
        &[&discharge_message(token), receipt_commitment],
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkMlOracleError {
    Shape,
    CaveatMismatch,
    BadVerifierTag,
    LayerDigestMismatch,
    NonlinearGraphMismatch,
    NonlinearInputMismatch,
    InputCommitmentMismatch,
    OutputDigestMismatch,
    BoundaryMismatch,
    Bonsai(BonsaiVerifyError),
    OpticShout(OpticShoutError),
}

fn bonsai_receipt_transcript(caveat_digest: &Digest50, boundary: Option<&UmemBoundary>) -> Transcript {
    let mut t = Transcript::new(b"bushel.zkml.bonsai.optic.v1");
    t.absorb(b"caveat", caveat_digest);
    if let Some(b) = boundary {
        t.absorb(b"umem-boundary", &b.to_bytes());
    }
    t
}

/// Prove a [`VerifiedBonsaiLayerReceipt`] for `caveat` on input vector `x`, optionally chaining
/// `Optic + Shout` nonlinear lookup activation on `nonlinear_graph` and binding `umem_boundary`.
pub fn prove_bonsai_layer_receipt(
    caveat: &ZkMlBonsaiCaveat,
    layer: &TernaryGroupMatrix,
    nonlinear_graph: Option<&OpenHypergraph>,
    x: &[Fp],
    umem_boundary: Option<UmemBoundary>,
    rng: &mut XofRng,
) -> Result<(VerifiedBonsaiLayerReceipt, HadamardBonsaiStats), ZkMlOracleError> {
    caveat.validate_spec(layer, nonlinear_graph)?;
    if let Some(req) = caveat.required_umem_boundary
        && umem_boundary != Some(req)
    {
        return Err(ZkMlOracleError::BoundaryMismatch);
    }
    let block = caveat.hadamard_block as usize;
    let mut t = bonsai_receipt_transcript(&caveat.digest(), umem_boundary.as_ref());
    let (y, optic_proof, stats) =
        prove_bonsai_public_optic(layer, x, block, &caveat.model_layer_digest, &mut t, rng)
            .map_err(ZkMlOracleError::Bonsai)?;
    let nonlinear = match (caveat.nonlinear, nonlinear_graph) {
        (Some((_, quantize)), Some(graph)) => {
            let lookup_inputs = quantize.project(&y)?;
            let (nonlinear_outputs, proof) =
                prove_optic_with_shout(graph, &lookup_inputs, lookup_inputs.len(), &mut t, rng)
                    .map_err(ZkMlOracleError::OpticShout)?;
            Some(BonsaiNonlinearStep { lookup_inputs, nonlinear_outputs, proof })
        }
        (None, None) => None,
        _ => return Err(ZkMlOracleError::NonlinearGraphMismatch),
    };
    let receipt = VerifiedBonsaiLayerReceipt { y, optic_proof, nonlinear, umem_boundary };
    if let Some(expected_in) = caveat.expected_input_commitment
        && receipt.optic_proof.x_commitment.root != expected_in
    {
        return Err(ZkMlOracleError::InputCommitmentMismatch);
    }
    if let Some(expected_out) = caveat.expected_output_digest
        && fp_vector_digest(receipt.effective_outputs()) != expected_out
    {
        return Err(ZkMlOracleError::OutputDigestMismatch);
    }
    Ok((receipt, stats))
}

/// Verify a [`VerifiedBonsaiLayerReceipt`] against `caveat`, `layer`, and optional `nonlinear_graph`.
pub fn verify_bonsai_layer_receipt(
    caveat: &ZkMlBonsaiCaveat,
    layer: &TernaryGroupMatrix,
    nonlinear_graph: Option<&OpenHypergraph>,
    receipt: &VerifiedBonsaiLayerReceipt,
) -> Result<(), ZkMlOracleError> {
    caveat.validate_spec(layer, nonlinear_graph)?;
    if let Some(req) = caveat.required_umem_boundary
        && receipt.umem_boundary != Some(req)
    {
        return Err(ZkMlOracleError::BoundaryMismatch);
    }
    if let Some(expected_in) = caveat.expected_input_commitment
        && receipt.optic_proof.x_commitment.root != expected_in
    {
        return Err(ZkMlOracleError::InputCommitmentMismatch);
    }
    let block = caveat.hadamard_block as usize;
    let mut t = bonsai_receipt_transcript(&caveat.digest(), receipt.umem_boundary.as_ref());
    verify_bonsai_public_optic(
        layer,
        &receipt.y,
        block,
        &caveat.model_layer_digest,
        &receipt.optic_proof,
        &mut t,
    )
    .map_err(ZkMlOracleError::Bonsai)?;

    match (caveat.nonlinear, nonlinear_graph, &receipt.nonlinear) {
        (None, None, None) => {}
        (Some((_, quantize)), Some(graph), Some(step)) => {
            let expected_inputs = quantize.project(&receipt.y)?;
            if step.lookup_inputs != expected_inputs {
                return Err(ZkMlOracleError::NonlinearInputMismatch);
            }
            verify_optic_with_shout(
                graph,
                &expected_inputs,
                &step.nonlinear_outputs,
                &[],
                &step.proof,
                &mut t,
            )
            .map_err(ZkMlOracleError::OpticShout)?;
        }
        _ => return Err(ZkMlOracleError::NonlinearGraphMismatch),
    }

    if let Some(expected_out) = caveat.expected_output_digest
        && fp_vector_digest(receipt.effective_outputs()) != expected_out
    {
        return Err(ZkMlOracleError::OutputDigestMismatch);
    }
    Ok(())
}

/// Check a discharge of a [`ZkMlBonsaiCaveat`]: checks caveat identity and the verifier's tag over
/// [`zkml_discharge_message`] FIRST (so unvouched receipts pay zero proof-verification work), then
/// verifies the Bonsai `Optic` + optional `Optic + Shout` nonlinear activation proof.
pub fn verify_zkml_discharge(
    caveat: &ZkMlBonsaiCaveat,
    layer: &TernaryGroupMatrix,
    nonlinear_graph: Option<&OpenHypergraph>,
    token: &DischargeToken,
    tag: &[u8],
    receipt: &VerifiedBonsaiLayerReceipt,
    verify_tag: impl FnOnce(PrincipalId, &[u8], &[u8]) -> bool,
) -> Result<(), ZkMlOracleError> {
    if token.verifier != caveat.verifier || token.caveat_id != caveat.caveat_id {
        return Err(ZkMlOracleError::CaveatMismatch);
    }
    let commitment = receipt.receipt_commitment();
    if !verify_tag(caveat.verifier, &zkml_discharge_message(token, &commitment), tag) {
        return Err(ZkMlOracleError::BadVerifierTag);
    }
    verify_bonsai_layer_receipt(caveat, layer, nonlinear_graph, receipt)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{
        AnchorView, AuthFailure, AuthGrant, BushelHost, CallAuthority, CallEvidence, DelegationLink,
        FloorChecker, GrantScope, HostOp, META_BUSHEL_ID, MacKeyring, MetaState, OrderingDomain, Refusal,
        SignedCall, SignedDischarge, TAB_SETTLE_BIT, TabOp, TabParams, ThirdPartyCaveat, link_message,
        table_digest,
    };
    use dsig_binfield::BinZkProfile;
    use dsig_field::rng::SplitMix64;
    use dsig_slab::Layout;
    use dsig_slab::twist::{params as twist_params, prove_umem_turn, segments, verify_umem_turn};
    use dsig_twist::{
        Init, Op as TwistOp, TwistWitness, UmemRoot, commit_umem_uniform, open_umem_uniform,
        verify_umem_uniform,
    };

    #[derive(Clone, Copy)]
    struct AnyFloor;
    impl FloorChecker for AnyFloor {
        fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            cert == floor
        }
    }

    fn sample_quantized_relu_lut() -> Vec<Fp> {
        // 64-entry quantized ReLU-like LUT: `[0..32) -> 0`, `[32..64) -> (i - 31) * 3`.
        (0..64u64)
            .map(|i| if i < 32 { Fp::ZERO } else { Fp::new((i - 31) * 3) })
            .collect()
    }

    /// Flip exactly ONE trit of `layer` at `(row, col)` (keeping `pos & neg == 0`).
    fn flip_one_trit(layer: &TernaryGroupMatrix, row: usize, col: usize) -> TernaryGroupMatrix {
        let mut mutated = layer.clone();
        let words_per_row = layer.cols / 64;
        let idx = row * words_per_row + (col >> 6);
        let bit = 1u64 << (col & 63);
        let is_pos = (mutated.pos_words[idx] & bit) != 0;
        let is_neg = (mutated.neg_words[idx] & bit) != 0;
        mutated.pos_words[idx] &= !bit;
        mutated.neg_words[idx] &= !bit;
        match (is_pos, is_neg) {
            (false, false) => mutated.pos_words[idx] |= bit, // 0 -> +1
            (true, false) => mutated.neg_words[idx] |= bit,  // +1 -> -1
            (false, true) => {}                              // -1 -> 0
            (true, true) => unreachable!("valid masks are disjoint"),
        }
        mutated
    }

    #[test]
    fn bonsai_optic_and_shout_nonlinear_receipt_verifies_and_rejects_one_trit_and_output_tamper() {
        const VERIFIER: PrincipalId = 11;
        let (rows, cols, block) = (16usize, 256usize, 256usize);
        let layer = TernaryGroupMatrix::sample_bonsai_layer(rows, cols, 0xB045_A101);
        let lut = sample_quantized_relu_lut();
        let nl_graph = build_lookup_activation_graph(&lut, 8).unwrap();
        let quant = NonlinearQuantize::LowBits { count: 8, bits: 6 };
        let boundary = UmemBoundary {
            init_root: UmemRoot::D32([0x10; 32]),
            final_root: UmemRoot::D32([0x20; 32]),
        };

        let caveat = ZkMlBonsaiCaveat {
            verifier: VERIFIER,
            caveat_id: 42,
            model_layer_digest: layer.transcript_digest(),
            rows: rows as u32,
            cols: cols as u32,
            hadamard_block: block as u32,
            expected_input_commitment: None,
            expected_output_digest: None,
            nonlinear: Some((nonlinear_graph_digest(&nl_graph), quant)),
            required_umem_boundary: Some(boundary),
        };

        let mut prng = SplitMix64::new(0xBEEF);
        let x: Vec<Fp> = (0..cols).map(|_| prng.fp()).collect();
        let (receipt, stats) = prove_bonsai_layer_receipt(
            &caveat,
            &layer,
            Some(&nl_graph),
            &x,
            Some(boundary),
            &mut XofRng::from_seed([0x31; 32]),
        )
        .unwrap();
        assert_eq!(stats.butterfly_muls, 0);
        assert_eq!(stats.trit_muls, 0);
        assert_eq!(stats.committed_butterfly_wires, 0);

        let token = DischargeToken {
            verifier: VERIFIER,
            caveat_id: 42,
            subject: 2,
            target_scope: GrantScope::Object(7, dregg_authmesh::ObjectName::index(1)),
            discharge_nonce: 1,
            call_bind: None,
            expiry_era: 10,
        };
        let vouched = |who: PrincipalId, msg: &[u8], tag: &[u8]| who == VERIFIER && msg == tag;
        let tag_of = |r: &VerifiedBonsaiLayerReceipt| zkml_discharge_message(&token, &r.receipt_commitment()).to_vec();

        // 1. Honest receipt + verifier tag discharges the caveat.
        assert_eq!(
            verify_zkml_discharge(&caveat, &layer, Some(&nl_graph), &token, &tag_of(&receipt), &receipt, vouched),
            Ok(())
        );

        // 2. Plain discharge tag (ignoring the receipt commitment) is rejected.
        let plain_tag = discharge_message(&token).to_vec();
        assert_eq!(
            verify_zkml_discharge(&caveat, &layer, Some(&nl_graph), &token, &plain_tag, &receipt, vouched),
            Err(ZkMlOracleError::BadVerifierTag)
        );

        // 3. 1-trit tamper on the verifier's matrix fails the pinned layer digest check.
        let tampered_layer = flip_one_trit(&layer, 5, 137);
        assert_eq!(
            verify_zkml_discharge(&caveat, &tampered_layer, Some(&nl_graph), &token, &tag_of(&receipt), &receipt, vouched),
            Err(ZkMlOracleError::LayerDigestMismatch)
        );

        // 4. 1-trit tamper by a dishonest prover: proves using `tampered_layer` under the genuine
        //    `caveat.model_layer_digest` and submits to the verifier holding genuine `layer` ->
        //    caught by `verify_bonsai_public_optic` (`InputSumcheck`)!
        let mut bad_t = bonsai_receipt_transcript(&caveat.digest(), Some(&boundary));
        let (bad_y, bad_optic, _) = prove_bonsai_public_optic(
            &tampered_layer,
            &x,
            block,
            &caveat.model_layer_digest,
            &mut bad_t,
            &mut XofRng::from_seed([0x32; 32]),
        )
        .unwrap();
        let bad_in = quant.project(&bad_y).unwrap();
        let (bad_nl_out, bad_nl_pf) =
            prove_optic_with_shout(&nl_graph, &bad_in, bad_in.len(), &mut bad_t, &mut XofRng::from_seed([0x33; 32]))
                .unwrap();
        let one_trit_forged_receipt = VerifiedBonsaiLayerReceipt {
            y: bad_y,
            optic_proof: bad_optic,
            nonlinear: Some(BonsaiNonlinearStep {
                lookup_inputs: bad_in,
                nonlinear_outputs: bad_nl_out,
                proof: bad_nl_pf,
            }),
            umem_boundary: Some(boundary),
        };
        assert_eq!(
            verify_zkml_discharge(
                &caveat,
                &layer,
                Some(&nl_graph),
                &token,
                &tag_of(&one_trit_forged_receipt),
                &one_trit_forged_receipt,
                vouched,
            ),
            Err(ZkMlOracleError::Bonsai(BonsaiVerifyError::InputSumcheck))
        );

        // 5. Tampering 1 nonlinear output value is caught by `Optic + Shout`.
        let mut bad_nl_receipt = receipt.clone();
        bad_nl_receipt.nonlinear.as_mut().unwrap().nonlinear_outputs[3] += Fp::ONE;
        assert!(matches!(
            verify_zkml_discharge(
                &caveat,
                &layer,
                Some(&nl_graph),
                &token,
                &tag_of(&bad_nl_receipt),
                &bad_nl_receipt,
                vouched,
            ),
            Err(ZkMlOracleError::OpticShout(_))
        ));

        // 6. Tampering 1 lookup input so it no longer matches `quant.project(&y)` is rejected.
        let mut bad_in_receipt = receipt.clone();
        bad_in_receipt.nonlinear.as_mut().unwrap().lookup_inputs[0] += Fp::ONE;
        assert_eq!(
            verify_zkml_discharge(
                &caveat,
                &layer,
                Some(&nl_graph),
                &token,
                &tag_of(&bad_in_receipt),
                &bad_in_receipt,
                vouched,
            ),
            Err(ZkMlOracleError::NonlinearInputMismatch)
        );

        // 7. Replaying a receipt against a different `UmemBoundary` is rejected.
        let wrong_boundary = UmemBoundary {
            init_root: boundary.init_root,
            final_root: UmemRoot::D32([0x99; 32]),
        };
        let wrong_caveat = ZkMlBonsaiCaveat { required_umem_boundary: Some(wrong_boundary), ..caveat };
        assert_eq!(
            verify_zkml_discharge(&wrong_caveat, &layer, Some(&nl_graph), &token, &tag_of(&receipt), &receipt, vouched),
            Err(ZkMlOracleError::BoundaryMismatch)
        );
    }

    #[test]
    fn bushel_host_suspends_on_zkml_bonsai_caveat_and_resumes_umem_twist_continuation_only_on_verified_discharge() {
        const ADMIN: PrincipalId = 1;
        const PAYER: PrincipalId = 2;
        const PAYEE: PrincipalId = 3;
        const TAB_BUSHEL: u64 = 1;

        // ---- Step 1: Turn 1 (`UmemTwistCo` on `ZkSlab` `Uniform`) executes & suspends at `R_1` ----
        let tp = twist_params(5, 10).unwrap();
        let seg_names: Vec<(String, usize)> = segments(&tp).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
        let seg_specs: Vec<(&str, usize)> = seg_names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let layout = Layout::new(&seg_specs).unwrap();
        let mut rng = XofRng::from_seed([0x61; 32]);

        let mem0: Vec<u64> = (0..32u64).map(|k| 0x5000 + k).collect();
        let ops1: Vec<TwistOp> = (0..1024usize)
            .map(|j| if j < 8 { TwistOp::Write(j as u32, 100 + j as u64) } else { TwistOp::Read((j % 32) as u32) })
            .collect();
        let (w1, mem1) = TwistWitness::execute_ops(&tp, &Init::Image(mem0.clone()), &ops1).unwrap();
        let (r0, st0) = commit_umem_uniform(tp.log_k, mem0, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        let (r1, st1) = commit_umem_uniform(tp.log_k, mem1.clone(), BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        let turn1 = prove_umem_turn(
            &layout,
            "ram",
            &tp,
            0,
            &w1,
            &st0,
            &st1,
            BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &mut rng,
        )
        .unwrap();
        verify_umem_turn(&layout, "ram", &tp, 0, &turn1, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain).unwrap();
        let suspended_boundary = turn1.boundary;
        assert_eq!(suspended_boundary, UmemBoundary { init_root: r0, final_root: r1 });

        // ---- Step 2: Register `ZkMlBonsaiCaveat` bound to `suspended_boundary` on `BushelHost` ----
        let mut keyring = MacKeyring::default();
        for p in [ADMIN, PAYER, PAYEE] {
            keyring.enroll(p, [p as u8; 32]);
        }
        let class_state = || MetaState {
            vk: table_digest(&[]),
            floor_spec: [2; 50],
            controller: ADMIN,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [0; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let anchor = AnchorView { root_era: 5, now_era: 5 };
        let mut host = BushelHost::new(keyring.clone(), AnyFloor, class_state(), anchor);

        // Register `TAB_BUSHEL` and open a tab escrow owned by PAYER so PAYEE needs the `zkML` caveat discharged.
        let mut reg_bushel = SignedCall {
            caller: ADMIN,
            root: ADMIN,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: META_BUSHEL_ID,
            instance_id: TAB_BUSHEL,
            seq: 0,
            op: HostOp::Register { genesis: class_state(), cert: vec![2u8; 50] },
            tag: Vec::new(),
        };
        reg_bushel.tag = keyring.tag(ADMIN, &host.signing_message(&reg_bushel.message())).unwrap();
        assert!(host.register_bushel(&reg_bushel).unwrap().accepted().is_some());

        let tab_params = TabParams {
            asset: TAB_BUSHEL,
            budget: 1000,
            grace: 10,
            expiry: 100,
            payer: PAYER,
            payee: PAYEE,
        };
        let mut open_call = SignedCall {
            caller: PAYER,
            root: PAYER,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            seq: 0,
            op: HostOp::OpenTab(tab_params),
            tag: Vec::new(),
        };
        open_call.tag = keyring.tag(PAYER, &host.signing_message(&open_call.message())).unwrap();
        assert!(host.submit(&open_call).unwrap().refusal().is_none());

        let (rows, cols, block) = (16usize, 256usize, 256usize);
        let layer = TernaryGroupMatrix::sample_bonsai_layer(rows, cols, 0xB045_A102);
        let lut = sample_quantized_relu_lut();
        let nl_graph = build_lookup_activation_graph(&lut, 8).unwrap();
        let quant = NonlinearQuantize::LowBits { count: 8, bits: 6 };
        let caveat = ZkMlBonsaiCaveat {
            verifier: ADMIN,
            caveat_id: 92,
            model_layer_digest: layer.transcript_digest(),
            rows: rows as u32,
            cols: cols as u32,
            hadamard_block: block as u32,
            expected_input_commitment: None,
            expected_output_digest: None,
            nonlinear: Some((nonlinear_graph_digest(&nl_graph), quant)),
            required_umem_boundary: Some(suspended_boundary),
        };
        let reg_tag = keyring.tag(ADMIN, &host.signing_message(&caveat.digest())).unwrap();
        host.register_zkml_bonsai_caveat(caveat.clone(), layer.clone(), Some(nl_graph.clone()), &reg_tag)
            .unwrap();
        assert_eq!(host.zkml_bonsai_caveat(ADMIN, 92), Some(&caveat));

        let own = AuthGrant::own(PAYER);
        let grant = AuthGrant {
            root: PAYER,
            holder: PAYEE,
            scope: GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1)),
            ops_mask: 1 << TAB_SETTLE_BIT,
            offset: 0,
            cap: 500,
            expiry_era: 15,
            caveats: vec![ThirdPartyCaveat { verifier: ADMIN, caveat_id: 92 }],
        };
        let link = DelegationLink {
            tag: keyring.tag(PAYER, &host.signing_message(&link_message(&own, &grant))).unwrap(),
            grant,
        };

        let make_settle = |host: &BushelHost<MacKeyring, AnyFloor>, nonce: u64, d_tag: Vec<u8>| {
            let token = DischargeToken {
                verifier: ADMIN,
                caveat_id: 92,
                subject: PAYEE,
                target_scope: GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1)),
                discharge_nonce: nonce,
                call_bind: None,
                expiry_era: 15,
            };
            let mut call = SignedCall {
                caller: PAYEE,
                root: PAYER,
                authority: CallAuthority::Chain(vec![link.clone()]),
                evidence: CallEvidence {
                    amplifier: None,
                    discharges: vec![SignedDischarge { token, tag: d_tag, transcript: None }],
                },
                bushel_id: TAB_BUSHEL,
                instance_id: 1,
                seq: 1,
                op: HostOp::Tab(TabOp::Settle { tick: 5 }),
                tag: Vec::new(),
            };
            call.tag = keyring.tag(PAYEE, &host.signing_message(&call.message())).unwrap();
            call
        };

        // Plain discharge without a verified `BonsaiPublicOpticProof` is refused.
        let tok1 = DischargeToken {
            verifier: ADMIN,
            caveat_id: 92,
            subject: PAYEE,
            target_scope: GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1)),
            discharge_nonce: 1,
            call_bind: None,
            expiry_era: 15,
        };
        let plain_tag = keyring.tag(ADMIN, &host.signing_message(&discharge_message(&tok1))).unwrap();
        let plain_call = make_settle(&host, 1, plain_tag);
        assert_eq!(host.submit(&plain_call).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadOracleTranscript)));

        // Prove the genuine Bonsai + `Optic + Shout` tool-call receipt bound to `suspended_boundary`.
        let mut prng = SplitMix64::new(0xCAFE);
        let x: Vec<Fp> = (0..cols).map(|_| prng.fp()).collect();
        let (receipt, stats) = prove_bonsai_layer_receipt(
            &caveat,
            &layer,
            Some(&nl_graph),
            &x,
            Some(suspended_boundary),
            &mut rng,
        )
        .unwrap();
        assert_eq!(stats.butterfly_muls, 0);
        assert_eq!(stats.committed_butterfly_wires, 0);

        // A 1-trit-tampered receipt is refused by `BushelHost::submit_with_zkml`.
        let bad_layer = flip_one_trit(&layer, 3, 71);
        let mut bad_t = bonsai_receipt_transcript(&caveat.digest(), Some(&suspended_boundary));
        let (bad_y, bad_optic, _) = prove_bonsai_public_optic(
            &bad_layer,
            &x,
            block,
            &caveat.model_layer_digest,
            &mut bad_t,
            &mut XofRng::from_seed([0x62; 32]),
        )
        .unwrap();
        let bad_in = quant.project(&bad_y).unwrap();
        let (bad_nl_out, bad_nl_pf) =
            prove_optic_with_shout(&nl_graph, &bad_in, bad_in.len(), &mut bad_t, &mut XofRng::from_seed([0x63; 32]))
                .unwrap();
        let bad_receipt = VerifiedBonsaiLayerReceipt {
            y: bad_y,
            optic_proof: bad_optic,
            nonlinear: Some(BonsaiNonlinearStep {
                lookup_inputs: bad_in,
                nonlinear_outputs: bad_nl_out,
                proof: bad_nl_pf,
            }),
            umem_boundary: Some(suspended_boundary),
        };
        let tok_bad = DischargeToken { discharge_nonce: 99, ..tok1 };
        let bad_tag = keyring
            .tag(ADMIN, &host.signing_message(&zkml_discharge_message(&tok_bad, &bad_receipt.receipt_commitment())))
            .unwrap();
        let bad_call = make_settle(&host, 99, bad_tag);
        assert_eq!(
            host.submit_with_zkml(&bad_call, &[((ADMIN, 92), &bad_receipt)]).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::BadOracleTranscript))
        );

        let tok2 = DischargeToken { discharge_nonce: 2, ..tok1 };
        let d_msg = zkml_discharge_message(&tok2, &receipt.receipt_commitment());
        let d_tag = keyring.tag(ADMIN, &host.signing_message(&d_msg)).unwrap();
        let valid_call = make_settle(&host, 2, d_tag);

        // Verified receipt discharges the caveat and accepts the call!
        let submitted = host.submit_with_zkml(&valid_call, &[((ADMIN, 92), &receipt)]).unwrap();
        assert_eq!(submitted.refusal(), None);
        assert!(host.discharge_consumed(ADMIN, 2));
        assert!(host.verify_log());

        // ---- Step 3: Turn 2 resumes from `R_1`, writes the verified `zkML` outputs into `umem`, commits `R_2` ----
        let inferred = receipt.effective_outputs();
        let ops2: Vec<TwistOp> = (0..1024usize)
            .map(|j| {
                if j < inferred.len() {
                    TwistOp::Write((16 + j) as u32, inferred[j].value())
                } else {
                    TwistOp::Read((j % 32) as u32)
                }
            })
            .collect();
        let (w2, mem2) = TwistWitness::execute_ops(&tp, &Init::Image(mem1), &ops2).unwrap();
        let (r2, st2) = commit_umem_uniform(tp.log_k, mem2, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        let turn2 = prove_umem_turn(
            &layout,
            "ram",
            &tp,
            1,
            &w2,
            &st1,
            &st2,
            BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &mut rng,
        )
        .unwrap();
        assert_eq!(turn1.boundary.final_root, turn2.boundary.init_root);
        verify_umem_turn(&layout, "ram", &tp, 1, &turn2, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain).unwrap();

        // Discharge every boundary root ONCE (`r1` opens both Turn 1's `final_claim` and Turn 2's `init_claim`).
        let c0 = vec![turn1.twist.init_claim.clone().unwrap()];
        let c1 = vec![turn1.twist.final_claim.clone(), turn2.twist.init_claim.clone().unwrap()];
        let c2 = vec![turn2.twist.final_claim.clone()];
        let op0 = open_umem_uniform(st0, &c0, &mut dsig_binfield::BinTranscript::new(b"b0")).unwrap();
        let op1 = open_umem_uniform(st1, &c1, &mut dsig_binfield::BinTranscript::new(b"b1")).unwrap();
        let op2 = open_umem_uniform(st2, &c2, &mut dsig_binfield::BinTranscript::new(b"b2")).unwrap();
        verify_umem_uniform(tp.log_k, r0, &c0, &op0, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut dsig_binfield::BinTranscript::new(b"b0")).unwrap();
        verify_umem_uniform(tp.log_k, r1, &c1, &op1, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut dsig_binfield::BinTranscript::new(b"b1")).unwrap();
        verify_umem_uniform(tp.log_k, r2, &c2, &op2, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut dsig_binfield::BinTranscript::new(b"b2")).unwrap();
    }
}
